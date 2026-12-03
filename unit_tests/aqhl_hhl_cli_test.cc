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
std::string bench(const std::string& directory, const std::string& file) {
    return std::string(AUTOQ_SOURCE_DIR) + "/benchmarks/all/" + directory + "/" + file;
}
bool contains(const std::string& text, const std::string& needle) {
    return text.find(needle) != std::string::npos;
}
}
// 4-qubit HHL of Zaman, Morrell and Wong (arXiv:2108.09004), qubits |b c1 c0 a>, run as
// a repeat-until-success loop. One pass maps |0000> to -sqrt(3)/4|0000> + 1/4|0001> +
// sqrt(3)/4|1000> + 3/4|1001> (Eq. 68); keeping a = 1 leaves 1/4|0001> + 3/4|1001>,
// which spans the same line as |0001> + 3|1001>. The loop invariant is a fixpoint.
// The circuit has no loop-invariant comment on its while line.
BOOST_AUTO_TEST_CASE(hhl_loop_is_valid) {
    Files f;
    auto r = f.run("aqhl " + quote(bench("aqhl_hhl", "pre.hsl")) + " " + quote(bench("aqhl_hhl", "circuit.qasm")) + " " +
                   quote(bench("aqhl_hhl", "post.hsl")) + " --proof-tree");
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
    auto r = f.run("aqhl " + quote(bench("aqhl_hhl", "pre.hsl")) + " " + quote(bench("aqhl_hhl", "circuit.qasm")) + " " +
                   quote(wrong));
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "NotIncluded"));
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
// The same circuit written with the registers b (1 qubit), c (2) and a (1):
// qb[0] = b[0], qb[1] = c[0], qb[2] = c[1], qb[3] = a[0]. |0001> + 3|1001> is
// (|0> + 3|1>) on b, |00> on c and |1> on a.
BOOST_AUTO_TEST_CASE(hhl_named_loop_is_valid) {
    Files f;
    auto r = f.run("aqhl " + quote(bench("aqhl_hhl_named", "pre.hsl")) + " " + quote(bench("aqhl_hhl_named", "circuit.qasm")) +
                   " " + quote(bench("aqhl_hhl_named", "post.hsl")));
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "Result: VALID (73 gates)"));
}
BOOST_AUTO_TEST_CASE(hhl_named_loop_wrong_post) {
    Files f;
    const auto wrong = f.write("post_wrong.hsl", "Extended Dirac\n{|0> + 2|1>}b ⊗ {|00>}c ⊗ {|1>}a\n");
    auto r = f.run("aqhl " + quote(bench("aqhl_hhl_named", "pre.hsl")) + " " + quote(bench("aqhl_hhl_named", "circuit.qasm")) +
                   " " + quote(wrong));
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "NotIncluded"));
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
