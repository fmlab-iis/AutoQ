/*****************************************************************************
 *  AUTOQ Timbuk parser – loading automata from file paths.
 *
 *  Reads file contents, strips line comments, parses Constants (if present),
 *  then dispatches by extension (.aut / .lsta / .hsl) to parse_timbuk,
 *  parse_automaton, or parse_extended_dirac. Also supports reading two
 *  automata plus optional loop-invariant files (find_all_loop_invariants).
 *  Depends on timbuk_parser_util.hh, timbuk_parser_grammar.hh,
 *  timbuk_parser_transitions.hh, timbuk_parser_dirac.hh.
 *
 *  Main functions (templates, defined in this header):
 *  - TimbukParser::ReadAutomaton(filepath)           Single file → one automaton.
 *  - TimbukParser::ReadAutomaton(filepath, do_not_throw...)  Same with error flag.
 *  - TimbukParser::ReadTwoAutomata(path1, path2, circuitPath, load_loop_invariants)
 *    Two automata. A non-empty circuitPath supplies the register list. Loop-invariant
 *    comments are read only when load_loop_invariants is true (the default).
 *****************************************************************************/
#ifndef AUTOQ_PARSING_TIMBUK_PARSER_LOADER_HH
#define AUTOQ_PARSING_TIMBUK_PARSER_LOADER_HH
#include "autoq/error_messages.hh"
#include "autoq/parsing/parser/timbuk_parser_util.hh"
#include "autoq/parsing/parser/timbuk_parser_grammar.hh"
#include "autoq/parsing/parser/timbuk_parser_transitions.hh"
#include "autoq/parsing/parser/timbuk_parser_dirac.hh"
#include "autoq/util/qasm_registers.hh"

namespace AUTOQ::Parsing {
/// Appends the SMT form of each line of a Constraints section to `target`,
/// then wraps the result in (and ...), or sets it to "true" if it is empty.
inline void append_constraints_as_smt(std::string &target, const std::string &constraints,
                                      const std::map<std::string, AUTOQ::Complex::Complex> &constants) {
    std::stringstream ss(AUTOQ::String::trim(constraints));
    std::string constraint;
    while (std::getline(ss, constraint, '\n'))
        target += EvaluationVisitor<>::ConstraintParser(constraint, constants).getSMTexpression();
    target = target.empty() ? "true" : "(and " + target + ")";
}
}  // namespace AUTOQ::Parsing

template <typename Symbol>
AUTOQ::Automata<Symbol> AUTOQ::Parsing::TimbukParser<Symbol>::ReadAutomaton(const std::string& filepath) {
    return AUTOQ::Parsing::TimbukParser<Symbol>::ReadAutomaton(filepath, true, nullptr);
}
template <typename Symbol>
AUTOQ::Automata<Symbol> AUTOQ::Parsing::TimbukParser<Symbol>::ReadAutomaton(const std::string& filepath, bool throw_on_undefined, bool* out_encountered_undefined) {
try {
    AUTOQ::Automata<Symbol> result;
    std::string automaton, constraints;
    std::string fileContents = AUTOQ::Util::ReadFile(filepath);
    AUTOQ::Parsing::strip_line_comments(fileContents);
    std::map<std::string, AUTOQ::Complex::Complex> constants;
    if (!boost::algorithm::ends_with(filepath, ".aut") && fileContents.find("Constants") != std::string::npos) {
        AUTOQ::Parsing::parse_constants_section(fileContents, constants);
        AUTOQ::Parsing::unify_complex_k(constants);
    }
    std::tie(automaton, constraints) = AUTOQ::Parsing::split_automaton_and_constraints(fileContents);
    if (boost::algorithm::ends_with(filepath, ".lsta")) {
        std::map<std::string, std::string> dummy_predicates;
        result = parse_automaton<Symbol>(automaton, constants, dummy_predicates, throw_on_undefined, out_encountered_undefined);
    } else if (boost::algorithm::ends_with(filepath, ".aut")) {
        result = parse_timbuk<Symbol>(automaton);
    } else if (boost::algorithm::ends_with(filepath, ".hsl")) {
        result = parse_extended_dirac<Symbol>(automaton, constants, constraints, throw_on_undefined, out_encountered_undefined);
    } else {
        THROW_AUTOQ_ERROR(AUTOQ::ErrorMessages::kFilenameExtensionUnsupported);
    }

    if constexpr (std::is_same_v<Symbol, AUTOQ::Symbol::Symbolic>) {
        append_constraints_as_smt(result.constraints, constraints, constants);
    }
    return result;
} catch (AutoQError &e) {
    AUTOQ::Util::Log::error(e.what());
    THROW_AUTOQ_ERROR("(while parsing the automaton: " + filepath + ")");
}
}

template <typename Symbol>
std::pair<std::vector<AUTOQ::Automata<Symbol>>, std::vector<int>> AUTOQ::Parsing::TimbukParser<Symbol>::ReadTwoAutomata(const std::string& filepath1, const std::string& filepath2, const std::string &circuitPath, bool load_loop_invariants) {
try {
    std::vector<std::string> filepathVec = {filepath1, filepath2};
    if (!circuitPath.empty() && load_loop_invariants) {
        auto filepathVec2 = AUTOQ::Parsing::find_all_loop_invariants(circuitPath.c_str());
        filepathVec.insert(filepathVec.end(), filepathVec2.begin(), filepathVec2.end());
    }
    std::vector<std::string> automatonVec(filepathVec.size());
    std::vector<std::string> fileContents(filepathVec.size());
    std::vector<std::string> constraints(filepathVec.size());
    std::vector<std::map<std::string, AUTOQ::Complex::Complex>> constants(filepathVec.size());

    for (size_t i = 0; i < filepathVec.size(); i++) {
        fileContents[i] = AUTOQ::Util::ReadFile(filepathVec[i]);
        AUTOQ::Parsing::strip_line_comments(fileContents[i]);
        if (!boost::algorithm::ends_with(filepathVec[i], ".aut") &&
            fileContents[i].find("Constants") != std::string::npos) {
            AUTOQ::Parsing::parse_constants_section(fileContents[i], constants[i]);
            AUTOQ::Parsing::unify_complex_k(constants[i]);
        }
        std::tie(automatonVec[i], constraints[i]) = AUTOQ::Parsing::split_automaton_and_constraints(fileContents[i]);
    }

    std::vector<AUTOQ::Automata<Symbol>> autVec;
    std::vector<int> qp;
    if (boost::algorithm::ends_with(filepathVec[0], ".hsl") && boost::algorithm::ends_with(filepathVec[1], ".hsl")) {
        const std::vector<AUTOQ::QasmRegister> registers =
            circuitPath.empty() ? std::vector<AUTOQ::QasmRegister>{} : AUTOQ::read_qasm_registers(circuitPath);
        std::tie(autVec, qp) = parse_n_extended_diracs<Symbol>(automatonVec, constants, constraints, registers);
    } else if (boost::algorithm::ends_with(filepathVec[0], ".lsta") && boost::algorithm::ends_with(filepathVec[1], ".lsta")) {
        autVec.reserve(filepathVec.size());
        for (size_t i = 0; i < filepathVec.size(); ++i) {
            std::map<std::string, std::string> dummy_predicates;
            autVec.emplace_back(parse_automaton<Symbol>(automatonVec[i], constants[i], dummy_predicates, true, nullptr));
        }
    } else {
        THROW_AUTOQ_ERROR(AUTOQ::ErrorMessages::kFilenameExtensionUnsupported);
    }

    for (size_t i = 0; i < autVec.size(); ++i)
        append_constraints_as_smt(autVec[i].constraints, constraints[i], constants[i]);
    return std::make_pair(autVec, qp);
} catch (AutoQError &e) {
    AUTOQ::Util::Log::error(e.what());
    THROW_AUTOQ_ERROR("(while parsing the automaton: " + filepath1 + " or " + filepath2 + ")");
}
}

#endif
