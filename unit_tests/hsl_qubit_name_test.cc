#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE HslQubitName
#include <boost/test/unit_test.hpp>
#include <filesystem>
#include <unistd.h>
#include <fstream>
#include <stdexcept>
#include <string>
#include "autoq/aut_description.hh"
#include "autoq/error.hh"
#include "autoq/inclusion.hh"
#include "autoq/parsing/parser/timbuk_parser.hh"

namespace {

struct Files {
    std::filesystem::path directory;
    Files() : directory() {
        auto pattern = (std::filesystem::temp_directory_path() / "autoq-hsl-name-XXXXXX").string();
        char* made = ::mkdtemp(pattern.data());
        if (made == nullptr) throw std::runtime_error("mkdtemp failed");
        directory = made;
    }
    ~Files() {
        std::error_code error;
        std::filesystem::remove_all(directory, error);
    }
    std::string write(const std::string& name, const std::string& content) const {
        const auto path = directory / name;
        std::ofstream out(path);
        out << content;
        if (!out) throw std::runtime_error("fixture write failed");
        return path.string();
    }
};

const char* kConstants = "Constants\nc1 := 1\nExtended Dirac\n";

std::string hsl(const std::string& body) {
    return std::string(kConstants) + body + "\n";
}

bool run(const std::string& pre, const std::string& circuit, const std::string& post) {
    Files files;
    const std::string pre_path = files.write("pre.hsl", hsl(pre));
    const std::string post_path = files.write("post.hsl", hsl(post));
    const std::string circuit_path = files.write("circuit.qasm", circuit);
    auto [auts, perm] = AUTOQ::Parsing::TimbukParser<AUTOQ::Symbol::Concrete>::ReadTwoAutomata(pre_path, post_path, circuit_path);
    AUTOQ::ConcreteAutomata state = auts.at(0);
    const bool executed = state.execute(circuit_path, perm);
    return executed && (state <<= auts.at(1));
}

}  // namespace

BOOST_AUTO_TEST_CASE(names_follow_qasm_declaration_order) {
    const char* circuit =
        "OPENQASM 2.0;\n"
        "include \"qelib1.inc\";\n"
        "qubit[1] a;\n"
        "qubit[1] b;\n"
        "x a[0];\n";
    BOOST_CHECK(run("{c1 |0>}b ⊗ {c1 |0>}a", circuit, "{c1 |1>}a ⊗ {c1 |0>}b"));
}

BOOST_AUTO_TEST_CASE(omitted_name_inherits_from_the_right) {
    const char* circuit =
        "OPENQASM 2.0;\n"
        "include \"qelib1.inc\";\n"
        "qubit[2] q;\n"
        "x q[0];\n";
    BOOST_CHECK(run("{c1 |0>} ⊗ {c1 |1>}q", circuit, "{c1 |1>}q ⊗ {c1 |1>}q"));
}

BOOST_AUTO_TEST_CASE(star_is_still_tensor_and_underscore_names_work) {
    const char* circuit =
        "OPENQASM 2.0;\n"
        "include \"qelib1.inc\";\n"
        "qubit[2] q_0;\n"
        "x q_0[0];\n";
    BOOST_CHECK(run("{c1 |0>} * {c1 |0>}q_0", circuit, "{c1 |1>} * {c1 |0>}q_0"));
}

BOOST_AUTO_TEST_CASE(power_repeats_the_register_name) {
    const char* circuit =
        "OPENQASM 2.0;\n"
        "include \"qelib1.inc\";\n"
        "qubit[3] p;\n"
        "x p[2];\n";
    BOOST_CHECK(run("{c1 |0>}^3 p", circuit, "{c1 |0>}p ⊗ {c1 |0>}p ⊗ {c1 |1>}p"));
}

BOOST_AUTO_TEST_CASE(union_takes_one_name_at_its_end) {
    const char* circuit =
        "OPENQASM 2.0;\n"
        "include \"qelib1.inc\";\n"
        "qubit[1] a;\n"
        "x a[0];\n";
    BOOST_CHECK(run("{c1 |0>} ∪ {c1 |1>}a", circuit, "{c1 |0>} ∪ {c1 |1>}a"));
}

BOOST_AUTO_TEST_CASE(unnamed_specification_still_uses_flattened_indices) {
    const char* circuit =
        "OPENQASM 2.0;\n"
        "include \"qelib1.inc\";\n"
        "qubit[1] a;\n"
        "qubit[1] b;\n"
        "x b[0];\n";
    BOOST_CHECK(run("{c1 |00>}", circuit, "{c1 |01>}"));
}

BOOST_AUTO_TEST_CASE(register_width_must_match) {
    Files files;
    const std::string pre = files.write("pre.hsl", hsl("{c1 |0>}a"));
    const std::string post = files.write("post.hsl", hsl("{c1 |0>}a"));
    const std::string circuit = files.write("circuit.qasm",
        "OPENQASM 2.0;\nqubit[2] a;\n");
    BOOST_CHECK_THROW(
        AUTOQ::Parsing::TimbukParser<AUTOQ::Symbol::Concrete>::ReadTwoAutomata(pre, post, circuit),
        AutoQError);
}

BOOST_AUTO_TEST_CASE(a_trailing_factor_needs_a_name_when_another_factor_has_one) {
    Files files;
    const std::string pre = files.write("pre.hsl", hsl("{c1 |0>}a ⊗ {c1 |0>}"));
    const std::string post = files.write("post.hsl", hsl("{c1 |0>}a ⊗ {c1 |0>}"));
    const std::string circuit = files.write("circuit.qasm",
        "OPENQASM 2.0;\nqubit[1] a;\nqubit[1] b;\n");
    BOOST_CHECK_THROW(
        AUTOQ::Parsing::TimbukParser<AUTOQ::Symbol::Concrete>::ReadTwoAutomata(pre, post, circuit),
        AutoQError);
}
