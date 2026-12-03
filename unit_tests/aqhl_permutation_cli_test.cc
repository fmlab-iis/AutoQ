#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE AqhlPermutationCli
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
namespace {
std::string quote(const std::string& s) {
    const std::string q(1, static_cast<char>(39));
    return q + s + q;
}
struct Files {
    std::filesystem::path directory{};
    Files() {
        auto pattern = (std::filesystem::temp_directory_path() / "autoq-aqhl-perm-XXXXXX").string();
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
bool contains(const std::string& text, const std::string& needle) {
    return text.find(needle) != std::string::npos;
}
// In {|sts>} the two s qubits are tied together, so the parser puts them next to
// each other: the automaton levels are (s, s, t) while the circuit still calls the
// qubits q[0]=s, q[1]=t, q[2]=s. The measurement and the reset must follow the
// same mapping as the gates.
const std::string kPre = R"QASM(Extended Dirac
{|sts> : |s|=1, |t|=1}
)QASM";
const std::string kPost = R"QASM(Extended Dirac
{|s0s> : |s|=1}
)QASM";
const std::string kMeasureT = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[3] q;
bit r;
r = measure q[1];
if (r) {
    x q[1];
}
)QASM";
const std::string kMeasureS = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[3] q;
bit r;
r = measure q[2];
if (r) {
    x q[1];
}
)QASM";
const std::string kResetT = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[3] q;

reset q[1];
)QASM";
const std::string kWhileT = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[3] q;
bit r;
r = measure q[1];
while (r) {
    x q[1];
    r = measure q[1];
}
)QASM";
const std::string kWhileS = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[3] q;
bit r;
r = measure q[2];
while (r) {
    x q[1];
    r = measure q[2];
}
)QASM";
std::pair<int, std::string> check(const Files& f, const std::string& circuit) {
    return f.run("aqhl " + quote(f.write("pre.hsl", kPre)) + " " + quote(f.write("circuit.qasm", circuit)) +
                 " " + quote(f.write("post.hsl", kPost)));
}
}
// Measuring t (q[1]) and flipping it when it is 1 leaves {|s0s>}.
BOOST_AUTO_TEST_CASE(measure_guard_follows_hsl_permutation) {
    Files f;
    auto r = check(f, kMeasureT);
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
// Measuring s (q[2]) and flipping t when s is 1 does not reach {|s0s>}: the branches
// give {|000>,|010>} and {|101>,|111>}.
BOOST_AUTO_TEST_CASE(measure_of_another_qubit_is_rejected) {
    Files f;
    auto r = check(f, kMeasureS);
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
// reset q[1] resets t, so {|sts>} becomes {|s0s>}.
BOOST_AUTO_TEST_CASE(reset_follows_hsl_permutation) {
    Files f;
    auto r = check(f, kResetT);
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
// while (r) with r measured on t (q[1]): the continue branch {|010>,|111>} is flipped
// into {|000>,|101>}, which is inside the entry space, so the invariant is the entry
// space; the exit branch {|000>,|101>} is {|s0s>}.
BOOST_AUTO_TEST_CASE(while_guard_follows_hsl_permutation) {
    Files f;
    auto r = check(f, kWhileT);
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "R.LP-a"));
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
// The same loop guarded on s (q[2]): the exit branch is {|000>,|010>}, which is not
// inside {|s0s>}.
BOOST_AUTO_TEST_CASE(while_guard_of_another_qubit_is_rejected) {
    Files f;
    auto r = check(f, kWhileS);
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
