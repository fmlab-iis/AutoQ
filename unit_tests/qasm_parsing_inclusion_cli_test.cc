/*****************************************************************************
 *  AUTOQ Tree Automata Library
 *
 *  Description:
 *    Tests for QASM parsing, inclusion checker, and CLI (subprocess)
 *
 *****************************************************************************/

#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE QasmParsingInclusionCli
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <utility>
#include <vector>

#include "autoq/symbol/concrete.hh"
#include "autoq/complex/complex.hh"
#include "autoq/parsing/parser/timbuk_parser.hh"
#include "autoq/serialization/timbuk_serializer.hh"
#include "autoq/inclusion.hh"
#include "test_util.hh"

using AUTOQ::Complex::Complex;
using AUTOQ::Symbol::Concrete;

struct Fixture {
    Fixture() {
        if constexpr (std::is_same_v<AUTOQ::Complex::Complex, AUTOQ::Complex::nTuple>) {
            AUTOQ::Complex::nTuple::N = 4;
        }
    }
};
BOOST_TEST_GLOBAL_FIXTURE(Fixture);

// Read the GroverFor pre/post specifications and QASM circuit, execute the
// circuit, and require the resulting automaton's language to be included in
// the postcondition. This exercises parsing, execution, and language inclusion.
BOOST_AUTO_TEST_CASE(qasm_parsing_minimal_circuit)
{
    std::string folder = test_dir_from_file(__FILE__, "testcase/GroverFor/");
    std::string pre = folder + "pre.hsl";
    std::string post = folder + "post.hsl";
    std::string circuit = folder + "circuit.qasm";

    auto [autVec, qp] = AUTOQ::Parsing::TimbukParser<Concrete>::ReadTwoAutomata(pre, post, circuit);
    auto aut = autVec.at(0);
    auto spec = autVec.at(1);
    autVec.erase(autVec.begin(), autVec.begin() + 2);

    bool ok = aut.execute(circuit, qp, autVec, {});
    BOOST_REQUIRE_MESSAGE(ok, "QASM execution failed for " + circuit);

    bool included = (aut <<= spec);
    BOOST_REQUIRE_MESSAGE(included, "Inclusion check failed after QASM parsing:\n"
        + AUTOQ::Serialization::TimbukSerializer::Serialize(aut)
        + AUTOQ::Serialization::TimbukSerializer::Serialize(spec));
}

// Copy the three-qubit basis automaton and require language inclusion in both
// directions, checking reflexivity/equality independently of circuit execution.
BOOST_AUTO_TEST_CASE(inclusion_checker_equal_automata)
{
    auto aut = AUTOQ::ConcreteAutomata::basis(3);
    auto spec = aut;
    BOOST_REQUIRE(aut <<= spec);
    BOOST_REQUIRE(spec <<= aut);
}

#ifndef AUTOQ_CLI_PATH
#define AUTOQ_CLI_PATH "autoq"
#endif

// Run the CLI and return its exit code and its combined stdout and stderr.
static std::pair<int, std::string> run_cli(const std::string& args)
{
    std::string cmd = std::string(AUTOQ_CLI_PATH) + " " + args + " 2>&1";
    FILE* pipe = popen(cmd.c_str(), "r");
    BOOST_REQUIRE_MESSAGE(pipe, "popen failed: " + cmd);
    std::string output;
    char buffer[512];
    while (fgets(buffer, sizeof(buffer), pipe) != nullptr)
        output += buffer;
    int status = pclose(pipe);
    return {WIFEXITED(status) ? WEXITSTATUS(status) : -1, output};
}

// Launch autoq ver on the three-qubit BV benchmark's precondition, QASM circuit,
// and postcondition. Successful end-to-end CLI verification must exit with zero.
BOOST_AUTO_TEST_CASE(cli_subprocess_verification)
{
    std::string folder = test_dir_from_file(__FILE__, "../benchmarks/all/BV/03/");
    std::string pre = folder + "pre.hsl";
    std::string post = folder + "post.hsl";
    std::string circuit = folder + "circuit.qasm";

    std::ostringstream cmd;
    cmd << AUTOQ_CLI_PATH << " ver \"" << pre << "\" \"" << circuit << "\" \"" << post << "\"";
    std::string cmd_str = cmd.str();

    int status = std::system(cmd_str.c_str());
    int exit_code = WEXITSTATUS(status);
    BOOST_REQUIRE_MESSAGE(exit_code == 0, "CLI verification failed (exit " + std::to_string(exit_code) + "): " + cmd_str);
}

// The union used to concatenate the constraints of both operands. Without a Constraints
// section, two if statements gave the unknown SMT constant truetruetruetrue.
BOOST_AUTO_TEST_CASE(union_joins_constraints_with_and)
{
    std::string dir = test_dir_from_file(__FILE__, "testcase/IfSymbolic/");
    auto aut = AUTOQ::Parsing::TimbukParser<AUTOQ::Symbol::Symbolic>::ReadAutomaton(dir + "pre.hsl");
    auto joined = [&](const std::string& a, const std::string& b) {
        auto left = aut, right = aut;
        left.constraints = a;
        right.constraints = b;
        return (left || right).constraints;
    };
    BOOST_CHECK_EQUAL(joined("true", "true"), "true");
    BOOST_CHECK_EQUAL(joined("true", "(> a 0)"), "(> a 0)");
    BOOST_CHECK_EQUAL(joined("(> a 0)", "true"), "(> a 0)");
    BOOST_CHECK_EQUAL(joined("(> a 0)", ""), "(> a 0)");
    BOOST_CHECK_EQUAL(joined("(> a 0)", "(> a 0)"), "(> a 0)");
    BOOST_CHECK_EQUAL(joined("(> a 0)", "(> b 0)"), "(and (> a 0) (> b 0))");

    auto f = [&](const std::string& name) { return " \"" + dir + name + "\""; };
    for (const std::string suffix : {".hsl", "_constrained.hsl"}) {
        for (const auto& [circuit, verdict] : std::vector<std::pair<std::string, std::string>>{
                {"teleport.qasm", "[OK]"}, {"teleport_bug.qasm", "[failed]"}}) {
            auto [code, output] = run_cli("ver" + f("pre" + suffix) + f(circuit) + f("post" + suffix));
            BOOST_CHECK_MESSAGE(code == 0, circuit + suffix + ":\n" + output);
            BOOST_CHECK_MESSAGE(output.find("The verification process " + verdict) != std::string::npos,
                circuit + suffix + ":\n" + output);
        }
    }
}
