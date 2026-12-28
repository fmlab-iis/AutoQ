#include <fstream>
#include <sstream>
#include <iostream>
#include "autoq/error.hh"
#include "autoq/error_messages.hh"
#include "autoq/parsing/parser/timbuk_parser.hh"
#include "autoq/serialization/timbuk_serializer.hh"
#include "autoq/aut_description.hh"
#include "autoq/inclusion.hh"
#include "autoq/weighted.hh"
#include "autoq/util/types.hh"
#include "autoq/util/util.hh"
#include "autoq/util/string.hh"
#include "autoq/parsing/ExtendedDirac/EvaluationVisitor.h"
#include "autoq/util/qasm_n_tuple.hh"
#include "autoq/complex/complex.hh"
#include <sys/wait.h>
#include <unistd.h>
#include <chrono>
#include <cctype>
#include <cstring>
#include <iomanip>
#include <regex>
#include <fenv.h>
#ifdef __APPLE__
#include <fenv_darwin.h>
#endif
#include <CLI11.hpp>
#include <version.h>

using namespace std;

constexpr int kExtractQubitError = -1;

int extract_qubit(const std::string& filename) {
    std::ifstream file(filename);
    if (!file.is_open()) {
        AUTOQ::Util::Log::error("Unable to open file");
        return kExtractQubitError;
    }

    std::string line;
    // OpenQASM 2 writes "qreg name[N];". OpenQASM 3 writes "qubit[N] name;" (#46).
    std::regex pattern(R"((?:qreg\s+\w+\s*\[\s*(\d+)\s*\]|qubit\s*\[\s*(\d+)\s*\]\s*\w+)\s*;)");
    std::smatch match;
    while (std::getline(file, line)) {
        if (std::regex_search(line, match, pattern)) {
            try {
                return std::stoi(match[1].matched ? match[1].str() : match[2].str());
            } catch (const std::out_of_range&) {
                THROW_AUTOQ_ERROR("The qubit count in \"" + line + "\" is too large.");
            }
        }
    }

    AUTOQ::Util::Log::error("Pattern not found");
    return kExtractQubitError;
}

namespace {
constexpr size_t kBytesPerMB = 1024 * 1024;

// CLI option names (placeholder names in help)
const char* kOptPreHsl = "pre.hsl";
const char* kOptCircuitQasm = "circuit.qasm";
const char* kOptPostHsl = "post.hsl";
const char* kOptCircuit1Qasm = "circuit1.qasm";
const char* kOptCircuit2Qasm = "circuit2.qasm";
const char* kOptStatesHsl = "states.hsl";

// CLI option description strings (reused across subcommands)
const char* kPreFileOpt = "the precondition file";
const char* kPostFileOpt = "the postcondition file";
const char* kStatesFileOpt = "the automaton file";
const char* kCircuitFileOpt = "the OpenQASM 2.0 or 3.0 circuit file";
const char* kLoopsumOpt = "Summarize loops using symbolic execution.";
const char* kLatexOpt = "Print the statistics for tables in LaTeX.";

// Parameter key and values for loop execution mode
const char* kParamLoop = "loop";
const char* kLoopManual = "manual";
const char* kLoopSymbolic = "symbolic";

// Number of elements to remove from autVec after ReadTwoAutomata (pre+circuit or aut+spec)
constexpr size_t kAutVecEraseCount = 2;

namespace EM = AUTOQ::ErrorMessages;

const char* kOutputLabel = "OUTPUT:\n";

void print_verification_result(int qubitNum, int gateCount, bool verify,
                               const chrono::steady_clock::time_point& start) {
    std::ostringstream oss;
    oss << "The quantum program has [" << qubitNum << "] qubits and ["
        << gateCount << "] gates. The verification process ["
        << (verify ? "OK" : "failed") << "] in ["
        << AUTOQ::Util::Convert::ToString(chrono::steady_clock::now() - start)
        << "] with [" << (AUTOQ::Util::getPeakRSS() / kBytesPerMB) << "MB] memory usage.";
    AUTOQ::Util::Log::info(oss.str());
}

void print_loop_invariant_result(bool verify) {
    AUTOQ::Util::Log::info(verify ? "[OK] The circuit execution satisfies the loop invariant."
                                  : "[ERROR] The circuit execution violates the loop invariant.");
}

bool is_word_at(const std::string& s, size_t i, const char* word) {
    if (i > 0) {
        const unsigned char prev = static_cast<unsigned char>(s[i - 1]);
        if (std::isalnum(prev) || prev == '_')
            return false;
    }
    const size_t n = std::strlen(word);
    if (s.compare(i, n, word) != 0)
        return false;
    if (i + n < s.size()) {
        const unsigned char c = static_cast<unsigned char>(s[i + n]);
        if (std::isalnum(c) || c == '_')
            return false;
    }
    return true;
}

// First if/while on one line, ignoring // comments. eq does not run either.
const char* control_flow_on_line(const std::string& line) {
    const char* found = nullptr;
    size_t at = std::string::npos;
    for (const char* word : {"if", "while"}) {
        for (size_t i = 0; i < line.size(); ++i) {
            if (i < at && is_word_at(line, i, word)) {
                found = word;
                at = i;
                break;
            }
        }
    }
    return found;
}

const char* circuit_control_flow(const std::string& filename) {
    std::ifstream file(filename);
    if (!file.is_open())
        THROW_AUTOQ_ERROR(std::string(EM::kOpenFilePrefix) + filename + ".");
    std::string line;
    while (std::getline(file, line)) {
        if (const char* word = control_flow_on_line(AUTOQ::String::strip_line_comment(line)))
            return word;
    }
    return nullptr;
}

void reject_eq_control_flow(const std::string& filename) {
    const char* word = circuit_control_flow(filename);
    if (word == nullptr)
        return;
    const std::string what = std::string(word) == "if" ? "if statements" : "while loops";
    THROW_AUTOQ_ERROR(what + " are not supported by eq: \"" + filename + "\".");
}

void print_equivalence_result(bool result,
                               const chrono::steady_clock::time_point& start) {
    std::ostringstream oss;
    oss << "The two quantum programs are verified to be ["
        << (result ? "equal" : "unequal") << "] in ["
        << AUTOQ::Util::Convert::ToString(chrono::steady_clock::now() - start)
        << "] with [" << (AUTOQ::Util::getPeakRSS() / kBytesPerMB) << "MB] memory usage.";
    AUTOQ::Util::Log::info(oss.str());
}
}  // namespace

using AUTOQ::adjust_N_in_nTuple;

template<typename Symbol>
static void run_execution_impl(const std::string& pre, const std::string& circuit,
                               const ParameterMap& params) {
    auto [autVec, qp] = AUTOQ::Parsing::TimbukParser<Symbol>::ReadTwoAutomata(pre, pre, circuit);
    auto aut = autVec.at(0);
    autVec.erase(autVec.begin(), autVec.begin() + kAutVecEraseCount);
    bool verify = aut.execute(circuit, qp, autVec, params);
    if (!autVec.empty()) print_loop_invariant_result(verify);
    aut.print_language(kOutputLabel);
}

static void run_execution(const std::string& pre, const std::string& circuit,
                          const ParameterMap& params) {
    auto aut1 = ReadAutomaton(pre);
    if (std::holds_alternative<AUTOQ::PredicateAutomata>(aut1)) {
        THROW_AUTOQ_ERROR(EM::kPredicatePrecondition);
    }
    if (std::holds_alternative<AUTOQ::SymbolicAutomata>(aut1) || AUTOQ::SymbolicAutomata::check_the_invariants_types(circuit) == "Symbolic")
        run_execution_impl<AUTOQ::Symbol::Symbolic>(pre, circuit, params);
    else
        run_execution_impl<AUTOQ::Symbol::Concrete>(pre, circuit, params);
}

static void run_equivalence(const std::string& circuit1, const std::string& circuit2,
                           const ParameterMap& params, bool latex,
                           const chrono::steady_clock::time_point& start) {
    int n1 = extract_qubit(circuit1);
    if (n1 == kExtractQubitError)
        THROW_AUTOQ_ERROR("Cannot extract qubit count from circuit: " + circuit1);
    int n2 = extract_qubit(circuit2);
    if (n2 == kExtractQubitError)
        THROW_AUTOQ_ERROR("Cannot extract qubit count from circuit: " + circuit2);
    reject_eq_control_flow(circuit1);
    reject_eq_control_flow(circuit2);
    if (params.contains("swta")) {
        bool equal = n1 == n2 && AUTOQ::WeightedAutomata::equivalent(circuit1, circuit2, n1);
        print_equivalence_result(equal, start);
        return;
    }
    AUTOQ::ConcreteAutomata aut = AUTOQ::ConcreteAutomata::prefix_basis(n1);
    AUTOQ::ConcreteAutomata aut2 = AUTOQ::ConcreteAutomata::prefix_basis(n2);
    aut.execute(circuit1, {}, {}, params);
    aut2.execute(circuit2, {}, {}, params);
    bool result = aut <<= aut2;
    if (latex) {
        // (latex stats output commented out)
    } else {
        print_equivalence_result(result, start);
    }
}

template<typename Symbol>
static void run_verification_impl(const std::string& pre, const std::string& post, const std::string& circuit,
                                  const ParameterMap& params, bool latex,
                                  const chrono::steady_clock::time_point& start) {
    const auto parse_start = std::chrono::steady_clock::now();
    auto [autVec, qp] = AUTOQ::Parsing::TimbukParser<Symbol>::ReadTwoAutomata(pre, post, circuit);
    const auto parse_end = std::chrono::steady_clock::now();
    auto aut = autVec.at(0);
    auto spec = autVec.at(1);
    aut.execution_stats()->startFromFileToAutomata = parse_start;
    aut.execution_stats()->endFromFileToAutomata = parse_end;
    autVec.erase(autVec.begin(), autVec.begin() + kAutVecEraseCount);
    bool verify;
    if (params.contains("swta")) {
        if constexpr (std::is_same_v<Symbol, AUTOQ::Symbol::Concrete>) {
            const bool same_color = params.contains("same-color");
            if (!AUTOQ::WeightedAutomata::supports(aut, spec, !same_color))
                THROW_AUTOQ_ERROR("SWTA requires finite, layered concrete specifications. "
                    "For independent color choices use ver without --swta. "
                    "Use --same-color only for intentionally aligned colors.");
            AUTOQ::WeightedAutomata result(aut);
            verify = aut.execute(circuit, qp, autVec, params, &result)
                && result.color_included_in(spec);
        } else {
            THROW_AUTOQ_ERROR("Use ver without --swta for symbolic specifications.");
        }
    } else {
        verify = aut.execute(circuit, qp, autVec, params);
        verify &= (aut <<= spec);
    }
    if (latex)
        aut.print_stats();
    else
        print_verification_result(aut.qubitNum, aut.execution_stats()->gateCount, verify, start);
}

static void run_verification(const std::string& pre, const std::string& post, const std::string& circuit,
                             const ParameterMap& params, bool latex,
                             const chrono::steady_clock::time_point& start) {
    auto spec1 = ReadAutomaton(post);
    auto pre1 = ReadAutomaton(pre);
    if (std::holds_alternative<AUTOQ::SymbolicAutomata>(spec1) || std::holds_alternative<AUTOQ::SymbolicAutomata>(pre1) || AUTOQ::SymbolicAutomata::check_the_invariants_types(circuit) == "Symbolic") {
        if (std::holds_alternative<AUTOQ::PredicateAutomata>(pre1))
            THROW_AUTOQ_ERROR(EM::kPredicatePrecondition);
        run_verification_impl<AUTOQ::Symbol::Symbolic>(pre, post, circuit, params, latex, start);
    } else if (std::holds_alternative<AUTOQ::PredicateAutomata>(spec1)) {
        THROW_AUTOQ_ERROR(EM::kPredicateAutomataPost);
    } else if (std::holds_alternative<AUTOQ::ConcreteAutomata>(spec1)) {
        std::visit([](auto&& arg) {
            if constexpr (!std::is_same_v<std::decay_t<decltype(arg)>, AUTOQ::ConcreteAutomata>)
                THROW_AUTOQ_ERROR(EM::kConcretePostPre);
        }, pre1);
        run_verification_impl<AUTOQ::Symbol::Concrete>(pre, post, circuit, params, latex, start);
    } else {
        THROW_AUTOQ_ERROR(EM::kUnsupportedPostType);
    }
}

int main(int argc, char **argv) {
try {
    // set_timeout(600);
#ifndef __EMSCRIPTEN__  // WebAssembly has no floating-point exception traps
    feenableexcept(FE_ALL_EXCEPT & ~FE_INEXACT);
#endif

    CLI::App app{"AutoQ 2.0: An automata-based C++ tool for quantum program verification."};
    std::string pre, circuit, post, circuit1, circuit2;

    bool summarize_loops = false;
    CLI::App* execution = app.add_subcommand("ex", "Execute a quantum circuit with a given precondition.");
    execution->add_option(kOptPreHsl, pre, kPreFileOpt)->required()->type_name("");
    execution->add_option(kOptCircuitQasm, circuit, kCircuitFileOpt)->required()->type_name("");
    execution->add_flag("--loopsum", summarize_loops, kLoopsumOpt);
    execution->callback([&]() {
        adjust_N_in_nTuple(circuit);
    });

    bool latex = false;
    bool swta = false;
    bool same_color = false;
    CLI::App* verification = app.add_subcommand("ver", "Verify the execution result against a given postcondition.");
    verification->add_option(kOptPreHsl, pre, kPreFileOpt)->required()->type_name("");
    verification->add_option(kOptCircuitQasm, circuit, kCircuitFileOpt)->required()->type_name("");
    verification->add_option(kOptPostHsl, post, kPostFileOpt)->required()->type_name("");
    verification->add_flag("--loopsum", summarize_loops, kLoopsumOpt);
    verification->add_flag("-l,--latex", latex, kLatexOpt);
    auto* weighted_ver = verification->add_flag("--swta", swta, "Use finite SWTA for concrete specifications.");
    verification->add_flag("--same-color", same_color, "Match each input color word to the same postcondition word.")
        ->needs(weighted_ver);
    verification->callback([&]() {
        adjust_N_in_nTuple(circuit);
    });

    CLI::App* equivalence_checking = app.add_subcommand("eq", "Check equivalence of two given quantum circuits.");
    equivalence_checking->add_option(kOptCircuit1Qasm, circuit1, kCircuitFileOpt)->required()->type_name("");
    equivalence_checking->add_option(kOptCircuit2Qasm, circuit2, kCircuitFileOpt)->required()->type_name("");
    equivalence_checking->add_flag("--loopsum", summarize_loops, kLoopsumOpt);
    equivalence_checking->add_flag("-l,--latex", latex, kLatexOpt);
    equivalence_checking->add_flag("--swta", swta, "Compare SWTA operators up to one global phase.");
    equivalence_checking->callback([&]() {
        adjust_N_in_nTuple(circuit1);
        adjust_N_in_nTuple(circuit2);
    });

    CLI::App* print = app.add_subcommand("print", "Print the set of quantum states.");
    print->add_option(kOptStatesHsl, pre, kStatesFileOpt)->required()->type_name("");

    CLI::Option* version = app.add_flag("-v,--version", "Print the full Git commit hash ID.");

    // bool short_time = false, long_time = false;
    // app.add_flag("-t", short_time, "print times");
    // app.add_flag("--time", long_time, "print times");
    CLI11_PARSE(app, argc, argv); // Parse the command-line arguments

    if (*version) {
        AUTOQ::Util::Log::info(AUTOQ_GIT_SHA);
        return 0;
    }

    auto start = chrono::steady_clock::now();
    // bool runConcrete; // or runSymbolic
    ParameterMap params;
    params[kParamLoop] = kLoopManual;
    if (summarize_loops) {
        params[kParamLoop] = kLoopSymbolic;
    }
    if (swta) {
        if (summarize_loops || latex)
            THROW_AUTOQ_ERROR("--swta cannot be combined with --loopsum or --latex.");
        params["swta"] = "1";
        if (same_color)
            params["same-color"] = "1";
    }
    if (execution->parsed()) {
        run_execution(pre, circuit, params);
    } else if (verification->parsed()) {
        run_verification(pre, post, circuit, params, latex, start);
    } else if (equivalence_checking->parsed()) {
        run_equivalence(circuit1, circuit2, params, latex, start);
    } else if (print->parsed()) {
        auto aut = ReadAutomaton(pre);
        std::visit([](auto& aut){
            aut.print_language();
        }, aut);
    } else {
        THROW_AUTOQ_ERROR(EM::kNoMode);
    }
    /**************/
    // if (long_time) {
    //     if (runConcrete)
    //         std::cout << "=\n"
    //                 << "The total time spent on gate operations (excluding remove_useless and reduce) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::ConcreteAutomata::total_gate_time - AUTOQ::ConcreteAutomata::total_removeuseless_time - AUTOQ::ConcreteAutomata::total_reduce_time) << "].\n"
    //                 << "The total time spent on remove_useless(...) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::ConcreteAutomata::total_removeuseless_time) << "].\n"
    //                 << "The total time spent on reduce(...) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::ConcreteAutomata::total_reduce_time) << "].\n"
    //                 << "The total time spent on check_inclusion(...) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::ConcreteAutomata::total_include_time) << "].\n";
    //     else
    //         std::cout << "=\n"
    //                 << "The total time spent on gate operations (excluding remove_useless and reduce) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::SymbolicAutomata::total_gate_time - AUTOQ::SymbolicAutomata::total_removeuseless_time - AUTOQ::SymbolicAutomata::total_reduce_time) << "].\n"
    //                 << "The total time spent on remove_useless(...) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::SymbolicAutomata::total_removeuseless_time) << "].\n"
    //                 << "The total time spent on reduce(...) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::SymbolicAutomata::total_reduce_time) << "].\n"
    //                 << "The total time spent on check_inclusion(...) is [" << AUTOQ::Util::Convert::ToString(AUTOQ::SymbolicAutomata::total_include_time) << "].\n";
    // }
    /**************/
} catch (AutoQError &e) {
    AUTOQ::Util::Log::error(e.what());
    return 1;
} catch (const std::exception &e) {
    // Anything else is a bug or an input AutoQ does not check yet; report it
    // like an AutoQ error instead of aborting.
    AUTOQ::Util::Log::error(std::string("[ERROR] ") + e.what());
    return 1;
} catch (...) {
    AUTOQ::Util::Log::error("[ERROR] Unknown exception.");
    return 1;
}
    return 0;
}
