
// Generated from ExtendedDiracLexer.g4 by ANTLR 4.13.2

#pragma once


#include "antlr4-runtime.h"




class  ExtendedDiracLexer : public antlr4::Lexer {
public:
  enum {
    ADD = 1, BAR = 2, COMMA = 3, COLON = 4, DIV = 5, EQ = 6, LEFT_PARENTHESIS = 7, 
    LEFT_BRACE = 8, MUL = 9, NE = 10, NEWLINES = 11, POWER = 12, PRIME = 13, 
    PROD = 14, RIGHT_ANGLE_BRACKET = 15, RIGHT_PARENTHESIS = 16, RIGHT_BRACE = 17, 
    SEMICOLON = 18, SETMINUS = 19, STR = 20, LABEL = 21, SUB = 22, SUM = 23, 
    UNION = 24, WS = 25, LOGICAL_AND = 26, LOGICAL_OR = 27, LOGICAL_NOT = 28, 
    LESS_THAN = 29, LESS_EQUAL = 30, GREATER_EQUAL = 31
  };

  explicit ExtendedDiracLexer(antlr4::CharStream *input);

  ~ExtendedDiracLexer() override;


      bool skipNewline = true;


  std::string getGrammarFileName() const override;

  const std::vector<std::string>& getRuleNames() const override;

  const std::vector<std::string>& getChannelNames() const override;

  const std::vector<std::string>& getModeNames() const override;

  const antlr4::dfa::Vocabulary& getVocabulary() const override;

  antlr4::atn::SerializedATNView getSerializedATN() const override;

  const antlr4::atn::ATN& getATN() const override;

  void action(antlr4::RuleContext *context, size_t ruleIndex, size_t actionIndex) override;

  // By default the static state used to implement the lexer is lazily initialized during the first
  // call to the constructor. You can call this function if you wish to initialize the static state
  // ahead of time.
  static void initialize();

private:

  // Individual action functions triggered by action() above.
  void NEWLINESAction(antlr4::RuleContext *context, size_t actionIndex);

  // Individual semantic predicate functions triggered by sempred() above.

};

