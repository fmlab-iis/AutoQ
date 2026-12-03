#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE AqhlHhlCli
#include <boost/test/unit_test.hpp>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <utility>
#include <sys/wait.h>
#include <unistd.h>
#ifndef AUTOQ_CLI_PATH
#define AUTOQ_CLI_PATH "autoq"
#endif
#ifndef AUTOQ_SOURCE_DIR
#define AUTOQ_SOURCE_DIR "."
#endif
namespace {
std::string quote(const std::string& s) {
    const std::string q(1, static_cast<char>(39));
    return q + s + q;
}
struct Files {
    std::filesystem::path directory{};
    Files() {
        auto pattern = (std::filesystem::temp_directory_path() / "autoq-aqhl-hhl-XXXXXX").string();
        char* p = ::mkdtemp(pattern.data());
        if (!p) throw std::runtime_error("mkdtemp failed");
        directory = p;
    }
    ~Files() { std::error_code e; std::filesystem::remove_all(directory, e); }
    std::string write(const std::string& name, const std::string& content) const {
        const auto path = (directory / name).string();
        std::ofstream f(path);
        f << content;
        if (!f) throw std::runtime_error("Fixture write failed");
        return path;
    }
    std::pair<int, std::string> run(const std::string& arguments) const {
        const char* override_path = std::getenv("AUTOQ_TEST_CLI");
        const std::string cli = override_path ? override_path : AUTOQ_CLI_PATH;
        const auto output = (directory / "output.txt").string();
        const auto cmd = quote(cli) + " " + arguments + " >" + quote(output) + " 2>&1";
        const int status = std::system(cmd.c_str());
        std::ifstream f(output);
        const std::string text((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>{});
        return {status != -1 && WIFEXITED(status) ? WEXITSTATUS(status) : -1, text};
    }
};
std::string bench(const std::string& file) {
    return std::string(AUTOQ_SOURCE_DIR) + "/benchmarks/all/aqhl_hhl/" + file;
}
bool contains(const std::string& text, const std::string& needle) {
    return text.find(needle) != std::string::npos;
}
std::string read_text(const std::string& path) {
    std::ifstream in(path);
    if (!in.is_open()) throw std::runtime_error("Cannot read " + path);
    return std::string((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>{});
}
void replace_all(std::string& text, const std::string& from, const std::string& to) {
    for (std::size_t at = text.find(from); at != std::string::npos; at = text.find(from, at + to.size()))
        text.replace(at, from.size(), to);
}
// The benchmark circuit with the register qb[4] split into named registers:
// qb[0] -> b[0], qb[1] -> c[0], qb[2] -> c[1], qb[3] -> a[0] (qubit order |b c1 c0 a>).
// Only the declarations differ, so the gates are exactly those of the benchmark.
std::string named_circuit(const std::string& declarations) {
    std::string text = read_text(bench("circuit.qasm"));
    replace_all(text, "qubit[4] qb;\n", declarations);
    replace_all(text, "qb[0]", "b[0]");
    replace_all(text, "qb[1]", "c[0]");
    replace_all(text, "qb[2]", "c[1]");
    replace_all(text, "qb[3]", "a[0]");
    if (text.find("qb") != std::string::npos)
        throw std::runtime_error("The benchmark circuit still mentions qb.");
    return text;
}
std::pair<int, std::string> run_named(const Files& f, const std::string& declarations, const std::string& post) {
    const auto pre_path = f.write("named_pre.hsl", "Extended Dirac\n{|0>}b ⊗ {|00>}c ⊗ {|0>}a\n");
    const auto circuit_path = f.write("named_circuit.qasm", named_circuit(declarations));
    const auto post_path = f.write("named_post.hsl", post);
    return f.run("aqhl " + quote(pre_path) + " " + quote(circuit_path) + " " + quote(post_path));
}
const std::string kDeclareBca = "qubit[1] b;\nqubit[2] c;\nqubit[1] a;\n";
const std::string kDeclareAcb = "qubit[1] a;\nqubit[2] c;\nqubit[1] b;\n";
// |0001> + 3|1001> is (|0> + 3|1>) on b, |00> on c and |1> on a.
const std::string kNamedPost = "Extended Dirac\n{|0> + 3|1>}b ⊗ {|00>}c ⊗ {|1>}a\n";
const std::string kNamedWrongPost = "Extended Dirac\n{|0> + 2|1>}b ⊗ {|00>}c ⊗ {|1>}a\n";
}
// 4-qubit HHL of Zaman, Morrell and Wong (arXiv:2108.09004), qubits |b c1 c0 a>, run as
// a repeat-until-success loop. One pass maps |0000> to -sqrt(3)/4|0000> + 1/4|0001> +
// sqrt(3)/4|1000> + 3/4|1001> (Eq. 68); keeping a = 1 leaves 1/4|0001> + 3/4|1001>,
// which spans the same line as |0001> + 3|1001>. The loop invariant is a fixpoint.
// The circuit has no loop-invariant comment on its while line.
BOOST_AUTO_TEST_CASE(hhl_loop_is_valid) {
    Files f;
    auto r = f.run("aqhl " + quote(bench("pre.hsl")) + " " + quote(bench("circuit.qasm")) + " " +
                   quote(bench("post.hsl")) + " --proof-tree");
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "R.LP-a"));
    BOOST_CHECK(contains(r.second, "least fixpoint"));
    BOOST_CHECK(contains(r.second, "sqrt(3)"));
    BOOST_CHECK(contains(r.second, "Result: VALID (73 gates)"));
}
// The amplitudes of |0001> and |1001> are in ratio 1:3, so 1:2 must be rejected.
BOOST_AUTO_TEST_CASE(hhl_loop_wrong_post) {
    Files f;
    const auto wrong = f.write("post_wrong.hsl", "Extended Dirac\n{|0001> + 2|1001>}\n");
    auto r = f.run("aqhl " + quote(bench("pre.hsl")) + " " + quote(bench("circuit.qasm")) + " " +
                   quote(wrong));
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "NotIncluded"));
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
// The same circuit with named registers b (1 qubit), c (2) and a (1), declared in the
// order of the original qubits.
BOOST_AUTO_TEST_CASE(hhl_named_registers_are_valid) {
    Files f;
    auto r = run_named(f, kDeclareBca, kNamedPost);
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "Result: VALID (73 gates)"));
}
BOOST_AUTO_TEST_CASE(hhl_named_registers_wrong_post) {
    Files f;
    auto r = run_named(f, kDeclareBca, kNamedWrongPost);
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "NotIncluded"));
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
// Declaring the registers as a, c, b moves the qubits, but every gate names its registers,
// and the factors of the .hsl files are reordered by name, so the verdicts do not change.
BOOST_AUTO_TEST_CASE(hhl_named_registers_do_not_depend_on_declaration_order) {
    Files f;
    auto valid = run_named(f, kDeclareAcb, kNamedPost);
    BOOST_CHECK_MESSAGE(valid.first == 0, valid.second);
    BOOST_CHECK(contains(valid.second, "Result: VALID (73 gates)"));
    auto invalid = run_named(f, kDeclareAcb, kNamedWrongPost);
    BOOST_CHECK_MESSAGE(invalid.first == 2, invalid.second);
    BOOST_CHECK(contains(invalid.second, "Result: INVALID"));
}
