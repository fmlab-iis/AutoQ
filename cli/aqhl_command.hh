#ifndef AUTOQ_CLI_AQHL_COMMAND_HH
#define AUTOQ_CLI_AQHL_COMMAND_HH
#include <chrono>
#include <iomanip>
#include <iostream>
#include <new>
#include <numeric>
#include <sstream>
#include <string>
#include <variant>
#include <vector>
#include <CLI11.hpp>
#include "autoq/aqhl/ast.hh"
#include "autoq/aqhl/forward.hh"
#include "autoq/aqhl/proof_tree.hh"
#include "autoq/aut_description.hh"
#include "autoq/error.hh"
#include "autoq/parsing/parser/timbuk_parser.hh"
#include "autoq/span/inclusion.hh"
#include "autoq/span/symbolic.hh"
#include "autoq/util/qasm_n_tuple.hh"
#include "autoq/util/qasm_regex.hh"
#include "autoq/util/util.hh"

// aqhl: forward check of {pre} program {post} using span inclusion.
// Supports gates, reset, if / if-else and while (invariants are computed as
// fixpoints) over concrete automata. If pre or post has free amplitude variables,
// both are read as symbolic automata: variables with the same name are shared,
// the constraints of pre are assumed and must imply those of post. Symbolic mode
// does no pruning and runs every loop for 2^n rounds (n qubits) instead of
// checking for a fixpoint. for and gate definitions are not
// supported yet.
struct AqhlCommand {
    std::string pre_path{}, circuit_path{}, post_path{};
    bool proof_tree = false;
    bool no_prune = false;
    bool no_post_set_check = false;
    bool timing = false;
    std::size_t max_generators = 8;
    AUTOQ::Span::Limits limits{};
    CLI::App* command = nullptr;

    explicit AqhlCommand(CLI::App& app) {
        command = app.add_subcommand("aqhl", "Forward aQHL check of {pre} program {post} using span inclusion (not language inclusion).");
        command->add_option("pre.hsl", pre_path, "the precondition file")->required()->type_name("");
        command->add_option("circuit.qasm", circuit_path, "the OpenQASM 2.0 or 3.0 circuit file")->required()->type_name("");
        command->add_option("post.hsl", post_path, "the postcondition file")->required()->type_name("");
        command->add_flag("--proof-tree", proof_tree, "Build and print the proof tree and the generating set of every predicate. Without it only the verdict is computed.");
        command->add_flag("--no-prune", no_prune, "Keep linearly dependent generators after measurements and joins.");
        command->add_flag("--no-post-set-check", no_post_set_check, "Check the postcondition with span inclusion only. By default set inclusion, which implies it, is tried first. The verdict is the same.");
        command->add_flag("--timing", timing, "Print the peak memory and the other, execution, inclusion and total times in seconds, for every verdict.");
        command->add_option("--max-generators", max_generators, "Generators printed per predicate; 0 prints all (default 8)")->check(CLI::NonNegativeNumber);
        command->add_option("--max-runs", limits.runs, "Run limit applied separately to A and B; 0 disables")->check(CLI::NonNegativeNumber);
        command->add_option("--max-basis-runs", limits.basis, "Retained B generator limit; 0 disables")->check(CLI::NonNegativeNumber);
        command->add_option("--max-tuple-states", limits.tuples, "Cumulative tuple visits/frontier limit; 0 disables")->check(CLI::NonNegativeNumber);
        command->add_option("--max-equations", limits.equations, "Cumulative equation limit; 0 disables")->check(CLI::NonNegativeNumber);
        command->add_option("--max-search-steps", limits.search_steps, "Enumeration step limit, default 1000000; 0 disables")->check(CLI::NonNegativeNumber);
        command->add_option("--max-depth", limits.depth, "Depth guard, default 512; 0 disables")->check(CLI::NonNegativeNumber);
        command->callback([this]() { AUTOQ::adjust_N_in_nTuple(circuit_path); });
    }

    bool parsed() const { return command->parsed(); }

    int run() const {
        try {
            return run_checked();
        } catch (const std::bad_alloc&) {
            std::cout << "Result: OOM (out of memory)" << std::endl;
            return AUTOQ::AQHL::exit_code(AUTOQ::AQHL::Verdict::Inconclusive);
        }
    }

private:
    using Clock = std::chrono::steady_clock;

    int run_checked() const {
        const auto start = Clock::now();
        const auto pre_variant = ReadAutomaton(pre_path);
        const auto post_variant = ReadAutomaton(post_path);
        const auto supported = [](const auto& v) {
            return std::holds_alternative<AUTOQ::ConcreteAutomata>(v) ||
                   std::holds_alternative<AUTOQ::SymbolicAutomata>(v);
        };
        if (!supported(pre_variant) || !supported(post_variant))
            THROW_AUTOQ_ERROR("aqhl supports only concrete or symbolic pre/post automata.");
        if (std::holds_alternative<AUTOQ::ConcreteAutomata>(pre_variant) &&
            std::holds_alternative<AUTOQ::ConcreteAutomata>(post_variant))
            return run_with<AUTOQ::Symbol::Concrete>(start);
        // Free variables on either side: read both as symbolic so shared names match.
        return run_with<AUTOQ::Symbol::Symbolic>(start);
    }

    // execution: forward proof construction without the inclusion checks in it.
    // inclusion: all span inclusion checks, including those inside the proof.
    // other:     everything else up to the verdict (mostly reading the inputs).
    // Whole microseconds are used so that the three parts add up to total exactly.
    static void print_timing(Clock::duration total, Clock::duration execution, Clock::duration inclusion) {
        const auto us = [](Clock::duration d) {
            return std::chrono::duration_cast<std::chrono::microseconds>(d).count();
        };
        const auto text = [](long long t) {
            std::ostringstream out;
            out << t / 1000000 << '.' << std::setw(6) << std::setfill('0') << t % 1000000 << 's';
            return out.str();
        };
        std::cout << "Memory: " << AUTOQ::Util::getPeakRSS() / (1024 * 1024) << "MB" << std::endl;
        std::cout << "Timing: other " << text(us(total) - us(execution) - us(inclusion))
                  << ", execution " << text(us(execution))
                  << ", inclusion " << text(us(inclusion))
                  << ", total " << text(us(total)) << std::endl;
    }

    template<class Sym>
    int run_with(const Clock::time_point start) const {
        using A = AUTOQ::Automata<Sym>;
        constexpr bool symbolic = std::is_same_v<Sym, AUTOQ::Symbol::Symbolic>;
        // aqhl computes loop invariants as fixpoints, so the while-line scan stays
        // off: a while line without "// invariant.hsl" must not be dereferenced.
        // The circuit is still passed so named tensor factors can be ordered by
        // the register declarations.
        auto [aut_vec, qubit_permutation] =
            AUTOQ::Parsing::TimbukParser<Sym>::ReadTwoAutomata(pre_path, post_path, circuit_path, false);
        const A start_aut = aut_vec.at(0);
        const A spec_aut = aut_vec.at(1);
        std::vector<int> perm = qubit_permutation;
        if (perm.empty()) {
            perm.resize(static_cast<std::size_t>(start_aut.qubitNum));
            std::iota(perm.begin(), perm.end(), 0);
        }

        AUTOQ::AQHL::Parser parser(AUTOQ::AQHL::read_lines(circuit_path), start_aut.qubitNum, perm);
        const AUTOQ::AQHL::Block program = parser.parse_program();

        const AUTOQ::QasmRegexes re{};
        AUTOQ::AQHL::ProofTree<A> tree;
        AUTOQ::AQHL::Config config;
        config.limits = limits;
        config.prune = !no_prune && !symbolic;
        config.post_set_check = !no_post_set_check;
        AUTOQ::AQHL::Prover<A> prover(tree, re, perm, start_aut.qubitNum, config);
        const std::size_t entry = tree.add_fresh(start_aut, "precondition (from the pre file)");
        const auto proof_start = Clock::now();
        AUTOQ::AQHL::Node core;
        if (proof_tree) {
            core = prover.prove_block(program, entry);
        } else {
            std::vector<AUTOQ::AQHL::Obligation> open;
            const A result = prover.image(program, start_aut, open);
            core = AUTOQ::AQHL::leaf("forward", "the program", entry,
                                     tree.add(result, "sp", "strongest postcondition"));
            core.obligations = std::move(open);
        }
        const auto execution = Clock::now() - proof_start - prover.inclusion_time();
        const std::size_t post_index = tree.add(spec_aut, "Q", "postcondition (from the post file)");

        std::vector<AUTOQ::AQHL::Obligation> obligations;
        if (start_aut.qubitNum != spec_aut.qubitNum) {
            AUTOQ::AQHL::Obligation mismatch;
            mismatch.text = tree.names[core.post] + " ⊆span Q";
            mismatch.result.message = "The precondition and postcondition have different qubit counts";
            obligations.push_back(std::move(mismatch));
        } else {
            obligations.push_back(prover.include_post(core.post, post_index));
        }
        tree.root = AUTOQ::AQHL::order(std::move(core), entry, post_index, std::move(obligations));

        const auto final_verdict = AUTOQ::AQHL::verdict(tree);
        const auto total = Clock::now() - start;
        if (proof_tree) AUTOQ::AQHL::print(std::cout, tree, max_generators);
        else AUTOQ::AQHL::print_failures(std::cout, tree.root);
        if constexpr (symbolic)
            std::cout << "SMT calls: " << AUTOQ::Span::Sym::smt_calls() << std::endl;
        if (timing) print_timing(total, execution, prover.inclusion_time());
        std::cout << "Result: " << AUTOQ::AQHL::verdict_name(final_verdict)
                  << " (" << AUTOQ::AQHL::count_gates(program) << " gates)" << std::endl;
        return AUTOQ::AQHL::exit_code(final_verdict);
    }
};
#endif
