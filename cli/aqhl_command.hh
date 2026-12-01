#ifndef AUTOQ_CLI_AQHL_COMMAND_HH
#define AUTOQ_CLI_AQHL_COMMAND_HH
#include <fstream>
#include <iostream>
#include <numeric>
#include <optional>
#include <regex>
#include <string>
#include <variant>
#include <vector>
#include <CLI11.hpp>
#include "autoq/aqhl/proof_tree.hh"
#include "autoq/aut_description.hh"
#include "autoq/error.hh"
#include "autoq/parsing/parser/timbuk_parser.hh"
#include "autoq/span/inclusion.hh"
#include "autoq/util/qasm_n_tuple.hh"
#include "autoq/util/string.hh"

// aqhl: forward check of {pre} circuit {post} using span inclusion.
// Only straight-line circuits over concrete automata are supported so far.
struct AqhlCommand {
    std::string pre_path{}, circuit_path{}, post_path{};
    bool proof_tree = false;
    std::size_t max_generators = 8;
    AUTOQ::Span::Limits limits{};
    CLI::App* command = nullptr;

    explicit AqhlCommand(CLI::App& app) {
        command = app.add_subcommand("aqhl", "Forward aQHL check of {pre} circuit {post} using span inclusion (not language inclusion).");
        command->add_option("pre.hsl", pre_path, "the precondition file")->required()->type_name("");
        command->add_option("circuit.qasm", circuit_path, "the OpenQASM 2.0 or 3.0 circuit file")->required()->type_name("");
        command->add_option("post.hsl", post_path, "the postcondition file")->required()->type_name("");
        command->add_flag("--proof-tree", proof_tree, "Print the proof tree and the generating set of every predicate.");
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

    static bool starts_with(const std::string& s, const char* prefix) {
        return s.rfind(prefix, 0) == 0;
    }

    static bool unsupported_line(const std::string& line) {
        return starts_with(line, "for ") || starts_with(line, "while") || starts_with(line, "if") ||
               starts_with(line, "else") || starts_with(line, "}") || starts_with(line, "{") ||
               starts_with(line, "gate ") || starts_with(line, "reset") ||
               line.find("measure") != std::string::npos;
    }

    int run() const {
        const auto pre_variant = ReadAutomaton(pre_path);
        const auto post_variant = ReadAutomaton(post_path);
        if (!std::holds_alternative<AUTOQ::ConcreteAutomata>(pre_variant) ||
            !std::holds_alternative<AUTOQ::ConcreteAutomata>(post_variant))
            THROW_AUTOQ_ERROR("aqhl supports only concrete pre/post automata.");
        auto [aut_vec, qubit_permutation] =
            AUTOQ::Parsing::TimbukParser<AUTOQ::Symbol::Concrete>::ReadTwoAutomata(pre_path, post_path, circuit_path);
        AUTOQ::ConcreteAutomata current_aut = aut_vec.at(0);
        const AUTOQ::ConcreteAutomata spec_aut = aut_vec.at(1);
        std::vector<int> perm = qubit_permutation;
        if (perm.empty()) {
            perm.resize(static_cast<std::size_t>(current_aut.qubitNum));
            std::iota(perm.begin(), perm.end(), 0);
        }

        std::ifstream qasm(circuit_path);
        if (!qasm.is_open()) THROW_AUTOQ_ERROR("Unable to open the circuit file " + circuit_path + ".");
        const AUTOQ::QasmRegexes re{};
        AUTOQ::AQHL::ProofTree tree;
        std::size_t current = tree.add(current_aut, "A0");
        std::optional<AUTOQ::AQHL::Node> body;
        std::size_t gate_count = 0;
        std::string line;
        while (std::getline(qasm, line)) {
            line = AUTOQ::String::trim(line);
            if (line.empty()) continue;
            if (starts_with(line, "OPENQASM") || starts_with(line, "include ") ||
                starts_with(line, "//") || starts_with(line, "/*") ||
                starts_with(line, "bit") || starts_with(line, "PRINT_"))
                continue;
            if (starts_with(line, "STOP")) break;
            if (starts_with(line, "qreg ") || starts_with(line, "qubit")) {
                std::sregex_iterator it(line.begin(), line.end(), re.digit), end;
                for (; it != end; ++it)
                    if (std::stoi(it->str()) != current_aut.qubitNum)
                        THROW_AUTOQ_ERROR("The qubit count in the circuit differs from the precondition.");
                continue;
            }
            if (unsupported_line(line))
                THROW_AUTOQ_ERROR("aqhl does not support this line yet (only straight-line gates): " + line);
            current_aut.single_gate_execute(line, re, perm);
            ++gate_count;
            std::string program = line;
            while (!program.empty() && (program.back() == ';' || program.back() == ' '))
                program.pop_back();
            const std::size_t next = tree.add(current_aut, "A" + std::to_string(gate_count));
            AUTOQ::AQHL::Node step = AUTOQ::AQHL::leaf("Ax.UT", program, current, next);
            if (body) body = AUTOQ::AQHL::sequence(std::move(*body), std::move(step));
            else body = std::move(step);
            current = next;
        }

        AUTOQ::AQHL::Node core = body ? std::move(*body) : AUTOQ::AQHL::leaf("Ax.Skip", "skip", current, current);
        const std::size_t post_index = tree.add(spec_aut, "Q");

        AUTOQ::Span::Result result;
        if (current_aut.qubitNum != spec_aut.qubitNum) {
            result.message = "The precondition and postcondition have different qubit counts";
        } else {
            AUTOQ::Span::Options options;
            options.qubits = current_aut.qubitNum;
            options.limits = limits;
            result = AUTOQ::Span::check_inclusion(current_aut, spec_aut, options);
        }
        AUTOQ::AQHL::Obligation obligation{tree.names[current] + " ⊆span Q", result};
        tree.root = AUTOQ::AQHL::consequence(std::move(core), post_index, std::move(obligation));

        const auto final_verdict = AUTOQ::AQHL::verdict(tree);
        if (proof_tree) AUTOQ::AQHL::print(std::cout, tree, max_generators);
        else AUTOQ::AQHL::print_failures(std::cout, tree.root);
        std::cout << "Result: " << AUTOQ::AQHL::verdict_name(final_verdict)
                  << " (" << gate_count << " gates)" << std::endl;
        return AUTOQ::AQHL::exit_code(final_verdict);
    }
};
#endif
