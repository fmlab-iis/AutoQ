#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE AqhlCli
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
        auto pattern = (std::filesystem::temp_directory_path() / "autoq-aqhl-XXXXXX").string();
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
const std::string kPre = R"(Constants
c1 := 1
Extended Dirac
{c1 |00>}
)";
const std::string kPostRight = R"(Constants
c1 := 1
Extended Dirac
{c1 |11>}
)";
const std::string kPostWrong = R"(Constants
c1 := 1
Extended Dirac
{c1 |10>}
)";
const std::string kCircuit = R"(OPENQASM 2.0;
include "qelib1.inc";
qreg q[2];
x q[0];
cx q[0], q[1];
)";
bool contains(const std::string& text, const std::string& needle) {
    return text.find(needle) != std::string::npos;
}
}
// x q[0]; cx q[0],q[1] maps |00> to |11>. The tree is printed only on request.
BOOST_AUTO_TEST_CASE(valid_triple) {
    Files f;
    const auto pre = f.write("pre.hsl", kPre);
    const auto post = f.write("post.hsl", kPostRight);
    const auto circuit = f.write("circuit.qasm", kCircuit);
    const auto args = quote(pre) + " " + quote(circuit) + " " + quote(post);
    auto plain = f.run("aqhl " + args);
    BOOST_CHECK_MESSAGE(plain.first == 0, plain.second);
    BOOST_CHECK(contains(plain.second, "Result: VALID"));
    BOOST_CHECK(!contains(plain.second, "R.Or"));
    auto tree = f.run("aqhl " + args + " --proof-tree");
    BOOST_CHECK_MESSAGE(tree.first == 0, tree.second);
    BOOST_CHECK(contains(tree.second, "Ax.UT"));
    BOOST_CHECK(contains(tree.second, "R.SC"));
    BOOST_CHECK(contains(tree.second, "R.Or"));
    BOOST_CHECK(contains(tree.second, "A0 = "));
    BOOST_CHECK(contains(tree.second, "Q = "));
    BOOST_CHECK(contains(tree.second, "Result: VALID"));
}
// The wrong postcondition must be reported as INVALID with exit code 2.
BOOST_AUTO_TEST_CASE(invalid_triple) {
    Files f;
    const auto pre = f.write("pre.hsl", kPre);
    const auto post = f.write("post.hsl", kPostWrong);
    const auto circuit = f.write("circuit.qasm", kCircuit);
    auto r = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(post) + " --proof-tree");
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "NotIncluded"));
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
BOOST_AUTO_TEST_CASE(help_mentions_proof_tree) {
    Files f;
    auto r = f.run("aqhl --help");
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "--proof-tree"));
}
