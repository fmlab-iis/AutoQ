parser grammar ExtendedDiracParser;

options { tokenVocab=ExtendedDiracLexer; }

@members {
    bool isSymbolicAutomaton = false;
    std::set<std::string> predefinedConstants;

    bool areAllDigits(const std::string& text) {
        return std::all_of(text.begin(), text.end(), [](char c) { return '0' <= c && c <= '9'; });
    }
    bool isNonZero(const std::string& text) {
        return areAllDigits(text) && std::any_of(text.begin(), text.end(), [](char c) { return c != '0'; });
    }
    bool isALowercaseLetter(const std::string& text) {
        return text.length() == 1 && 'a' <= text.at(0) && text.at(0) <= 'z';
    }
    bool isAConstantBinaryString(const std::string& text) {
        return std::all_of(text.begin(), text.end(), [](char c) { return c == '0' || c == '1'; });
    }
}

// extendedDirac: accepted (WHERE NEWLINES muloperators)? EOF // EOF is important to ensure that the whole input is parsed.
//     ;

// muloperators: muloperator+
//     ;

// muloperator: complex PROD complex '=' complex (NEWLINES|EOF)  // We don't use MUL here because "complex"es may also contain MUL.
//     ;

// accepted: set
//     | set SETMINUS set
//     ;

expr: tset EOF
    | tset SETMINUS tset EOF;

// A qubit name is a suffix of one tensor factor (labeled), never of ⊗ itself.
// "{A} ∪ {B} search" names the whole union. "{S} ^ n p" keeps set POWER and names the power.
// Semicolons inside scset join *.hsl files while computing one factor's unit decomposition.
tset: labeled
    | tset (MUL|PROD) tset
    ;

labeled: scset (POWER N=STR { isNonZero($N.text) }? )? qubitName?
    ;

qubitName: STR
    | LABEL
    ;

scset: scset SEMICOLON set
    | set
    ;

set: set UNION set
    | LEFT_BRACE diracs RIGHT_BRACE
    | LEFT_BRACE diracs COLON varcons RIGHT_BRACE
    ;

diracs: dirac
    | diracs COMMA dirac
    ;

dirac: term
    | dirac (ADD|SUB) term
    ;

term: complex? BAR VStr=STR RIGHT_ANGLE_BRACKET
    | complex? SUM varcons BAR VStr=STR RIGHT_ANGLE_BRACKET
    | SUB BAR VStr=STR RIGHT_ANGLE_BRACKET
    | SUB SUM varcons BAR VStr=STR RIGHT_ANGLE_BRACKET
    ;
// (complex | complex op=MUL | SUB)? KET {
//         std::string text = $KET.text;           // Get the full text of the KET token
//         std::string state = text.substr(1, text.length() - 2); // Remove the first and last characters
//     };

complex: complex POWER n=STR { areAllDigits($n.text) }?
    | sub=SUB complex
    | complex op=(MUL|DIV) complex
    | complex op=(ADD|SUB) complex
    | LEFT_PARENTHESIS complex RIGHT_PARENTHESIS
    | func=STR LEFT_PARENTHESIS complex RIGHT_PARENTHESIS { $func.text == "real" || $func.text == "imag" || $func.text == "eipi" || $func.text == "ei2pi" }?
    // | ei2pi=STR LEFT_PARENTHESIS angle RIGHT_PARENTHESIS { $ei2pi.text == "ei2pi" }?
    // | digits=STR { areAllDigits($digits.text) }?
    // | sqrt2=STR { $sqrt2.text == "sqrt2" }?
    | var=STR // { if (!predefinedConstants.contains($var.text)) isSymbolicAutomaton = true; }
    ;

// angle: SUB? x=STR DIV y=STR { areAllDigits($x.text) && isNonZero($y.text) }?
//     | SUB? n=STR { areAllDigits($n.text) }?
//     ;

varcons: varcon
    | varcons COMMA varcon
    ;

varcon: BAR V=STR BAR EQ N=STR { isALowercaseLetter($V.text) && isNonZero($N.text) }? // can check if V is a single letter here
    | eq
    | ineq
    ;

eq: complex EQ complex; // V=STR EQ CStr=STR { isALowercaseLetter($V.text) && isAConstantBinaryString($CStr.text) }? // can check if V is a single letter here

// ineqs: ineq
//     | ineqs OR ineq
//     ;

ineq: complex NE complex; // L=STR NE R=STR { isALowercaseLetter($L.text) && (isALowercaseLetter($R.text) || isAConstantBinaryString($R.text)) }? // R can be a variable or a constant

// ijklens: ijklen
//     | ijklens COMMA ijklen
//     ;

// ijklen: BAR var=NAME BAR EQ len=STR { isALowercaseLetter($var.text) && isNonZero($len.text) }?
//     ;

// Constraint parsing grammar rules
predicate: eq
    | ineq
    | complex LESS_THAN complex
    | complex LESS_EQUAL complex
    | complex RIGHT_ANGLE_BRACKET complex
    | complex GREATER_EQUAL complex
    | LOGICAL_NOT predicate
    | predicate LOGICAL_AND predicate
    | predicate LOGICAL_OR predicate
    | LEFT_PARENTHESIS predicate RIGHT_PARENTHESIS;

// In the project root folder, execute:
// antlr4 -Dlanguage=Cpp -visitor src/ExtendedDirac/ExtendedDiracLexer.g4 && antlr4 -Dlanguage=Cpp -visitor src/ExtendedDirac/ExtendedDiracParser.g4 && mv src/ExtendedDirac/*.h include/autoq/parsing/ExtendedDirac/ && make debug
// antlr4 -Dlanguage=Cpp -visitor src/ExtendedDirac/ExtendedDiracLexer.g4 && antlr4 -Dlanguage=Cpp -visitor src/ExtendedDirac/ExtendedDiracParser.g4 && mv src/ExtendedDirac/*.h include/autoq/parsing/ExtendedDirac/ && make release