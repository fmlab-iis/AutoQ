#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE AqhlQilCli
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
        auto pattern = (std::filesystem::temp_directory_path() / "autoq-aqhl-qil-XXXXXX").string();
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
using Result = std::pair<int, std::string>;
std::string bench(const std::string& directory, const std::string& file) {
    return std::string(AUTOQ_SOURCE_DIR) + "/benchmarks/all/aqhl_qil/" + directory + "/" + file;
}
bool contains(const std::string& text, const std::string& needle) {
    return text.find(needle) != std::string::npos;
}
// Runs the files pre, circuit and post of one benchmark folder.
Result run_case(const Files& f, const std::string& directory, const std::string& circuit,
                const std::string& pre = "pre.hsl", const std::string& post = "post.hsl") {
    return f.run("aqhl " + quote(bench(directory, pre)) + " " + quote(bench(directory, circuit)) + " " +
                 quote(bench(directory, post)));
}
// Same, but with a postcondition given by an absolute path.
Result run_with_post(const Files& f, const std::string& directory, const std::string& circuit,
                     const std::string& post) {
    return f.run("aqhl " + quote(bench(directory, "pre.hsl")) + " " + quote(bench(directory, circuit)) + " " +
                 quote(post));
}
void expect_valid(const Result& r) {
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
void expect_invalid(const Result& r) {
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
}
// Fig. 1 of the QIL paper: h; cx maps |00> to (|00> + |11>)/sqrt2 and both qubits are measured
// into empty if branches. The result lies in span{|00>, |11>} but not in span{|00>}.
// bell/buggy.qasm is our own mutation (the paper gives no erroneous Bell program): without cx
// the state is (|00> + |10>)/sqrt2, which is outside span{|00>, |11>}.
BOOST_AUTO_TEST_CASE(bell_state) {
    Files f;
    expect_valid(run_case(f, "bell", "circuit.qasm"));
    expect_invalid(run_with_post(f, "bell", "circuit.qasm", f.write("post_wrong.hsl", "Extended Dirac\n{|00>}\n")));
    expect_invalid(run_case(f, "bell", "buggy.qasm"));
}
// GroverWhile/03 with the gate definitions removed and each ck replaced by seven controlled
// rotations of +-pi/3 (|beta|^2 = 127/256 - 9 sqrt(3)/32, close to (21/221)^2). The loop
// exits with the solution |0010111>. grover03/buggy.qasm is our own mutation (the QIL paper
// gives no erroneous Grover program): it drops the oracle that follows the first rotation, so
// qb[3] stays 1 and the first exit state is no longer |0010111>.
BOOST_AUTO_TEST_CASE(weakly_measured_grover_03) {
    Files f;
    expect_valid(run_case(f, "grover03", "circuit.qasm"));
    expect_invalid(run_with_post(f, "grover03", "circuit.qasm", f.write("post_wrong.hsl", "Constants\nc1 := 1\nExtended Dirac\n{c1 |0010110>}\n")));
    expect_invalid(run_case(f, "grover03", "buggy.qasm"));
}
// Fig. 9 and 10 of the QIL paper: the precondition is R (x) beta00 with R the state of qb[0],
// the program is CNOT, H, if M[q1] X, if M[q0] Z, and the assertion assert(q2, R) is the
// postcondition I (x) R. Every measurement branch maps psi linearly to k(psi) on qb[2]. If
// k(|0>), k(|1>) and k(|+>) are multiples of |0>, |1> and |+>, then k is a scalar, so these three
// choices of R cover every psi. teleport/buggy.qasm is Fig. 10b: the gates on qb[2] are swapped
// (z on outcome[1], x on outcome[0]), and some branch leaves R for each of the three states.
BOOST_AUTO_TEST_CASE(teleportation) {
    Files f;
    for (const char* psi : {"0", "1", "plus"}) {
        const std::string pre = std::string("pre_") + psi + ".hsl";
        const std::string post = std::string("post_") + psi + ".hsl";
        expect_valid(run_case(f, "teleport", "circuit.qasm", pre, post));
        expect_invalid(run_case(f, "teleport", "buggy.qasm", pre, post));
    }
}
// Fig. 12 of the QIL paper: the loop implements V = (I + i sqrt2 X)/sqrt3 on qb[1], so |0>
// ends in span{|0> + i sqrt2 |1>}. rus/buggy.qasm is Fig. 12b: line 2 (the reset x qb[0]) is
// missing.
BOOST_AUTO_TEST_CASE(repeat_until_success) {
    Files f;
    expect_valid(run_case(f, "rus", "circuit.qasm"));
    expect_invalid(run_case(f, "rus", "buggy.qasm"));
    expect_invalid(run_with_post(f, "rus", "circuit.qasm", f.write("post_wrong.hsl", "Extended Dirac\n{|00> + (2*i)|01>}\n")));
}
