/*****************************************************************************
 *  AUTOQ Tree Automata Library
 *
 *  Copyright (c) 2011  Ondra Lengal <ilengal@fit.vutbr.cz>
 *
 *  Description:
 *    Parser of Timbuk format.
 *
 *****************************************************************************/

#ifndef _AUTOQ_TIMBUK_PARSER_HH_
#define _AUTOQ_TIMBUK_PARSER_HH_

// AUTOQ headers
#include "autoq/aut_description.hh"
#include "autoq/complex/complex.hh"
#include "autoq/util/qasm_registers.hh"
#include <variant>

namespace AUTOQ
{
	namespace Parsing
	{
		template <typename SymbolType>
        struct TimbukParser;
	}
}


/**
 * @brief  Class for a parser of automata in the Timbuk format
 *
 * This class is a parser for automata in the Timbuk format.
 */
template <typename SymbolType>
struct AUTOQ::Parsing::TimbukParser
{
    // static AUTOQ::Automata<SymbolType> ParseString(std::string fileContents);
    static AUTOQ::Automata<SymbolType> ReadAutomaton(const std::string& filepath);
    static AUTOQ::Automata<SymbolType> ReadAutomaton(const std::string& filepath, bool throw_on_undefined, bool* out_encountered_undefined = nullptr);
    static AUTOQ::Automata<SymbolType> parse_extended_dirac_from_istream(std::istream *is, bool throw_on_undefined, bool* out_encountered_undefined, const std::map<std::string, AUTOQ::Complex::Complex> &constants = {}, const std::string &predicateConstraints = "");
    // load_loop_invariants scans while-lines for a trailing "// file.hsl". Callers that
    // compute those fixpoints themselves pass false and still get the register list.
    static std::pair<std::vector<AUTOQ::Automata<SymbolType>>, std::vector<int>> ReadTwoAutomata(const std::string& filepath1, const std::string& filepath2, const std::string &circuitPath = "", bool load_loop_invariants = true);
    static std::pair<std::vector<AUTOQ::Automata<SymbolType>>, std::vector<int>> parse_n_extended_diracs_from_istream(std::vector<std::istream*> isVec, const std::vector<std::map<std::string, AUTOQ::Complex::Complex>> &constantsVec, const std::vector<std::string> &predicateConstraintsVec, const std::vector<AUTOQ::QasmRegister> &registers = {});
};

std::variant<AUTOQ::Automata<AUTOQ::Symbol::Concrete>, AUTOQ::Automata<AUTOQ::Symbol::Symbolic>, AUTOQ::Automata<AUTOQ::Symbol::Predicate>> ReadAutomaton(const std::string& filepath);
std::variant<AUTOQ::Automata<AUTOQ::Symbol::Concrete>, AUTOQ::Automata<AUTOQ::Symbol::Predicate>> ReadPossiblyPredicateAutomaton(const std::string& filepath);

#endif
