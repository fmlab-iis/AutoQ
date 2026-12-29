#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE AqhlCav27Cli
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

// aqhl on the CAV27 benchmarks (benchmarks/CAV27): teleport, rus, hhl_pre_zero and
// hhl_pre_all. Correct circuits are VALID (exit code 0); buggy circuits are
// INVALID (exit code 2).
namespace {
std::string quote(const std::string& s) {
    const std::string q(1, static_cast<char>(39));
    return q + s + q;
}
struct Run {
    std::filesystem::path directory{};
    Run() {
        auto pattern = (std::filesystem::temp_directory_path() / "autoq-aqhl-cav27-XXXXXX").string();
        char* p = ::mkdtemp(pattern.data());
        if (!p) throw std::runtime_error("mkdtemp failed");
        directory = p;
    }
    ~Run() { std::error_code e; std::filesystem::remove_all(directory, e); }
    std::pair<int, std::string> aqhl(const std::string& pre, const std::string& circuit, const std::string& post) const {
        const char* override_path = std::getenv("AUTOQ_TEST_CLI");
        const std::string cli = override_path ? override_path : AUTOQ_CLI_PATH;
        const auto output = (directory / "output.txt").string();
        const auto cmd = quote(cli) + " aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(post) +
                         " >" + quote(output) + " 2>&1";
        const int status = std::system(cmd.c_str());
        std::ifstream f(output);
        const std::string text((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>{});
        return {status != -1 && WIFEXITED(status) ? WEXITSTATUS(status) : -1, text};
    }
};
std::string bench(const std::string& directory, const std::string& file) {
    return std::string(AUTOQ_SOURCE_DIR) + "/benchmarks/CAV27/" + directory + "/" + file;
}
bool contains(const std::string& text, const std::string& needle) {
    return text.find(needle) != std::string::npos;
}
void expect_valid(const std::string& dir, const std::string& pre, const std::string& circuit,
                  const std::string& post, const std::string& result_line) {
    Run run;
    const auto r = run.aqhl(bench(dir, pre), bench(dir, circuit), bench(dir, post));
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, result_line), r.second);
}
void expect_invalid(const std::string& dir, const std::string& pre, const std::string& circuit,
                    const std::string& post, const std::string& result_line) {
    Run run;
    const auto r = run.aqhl(bench(dir, pre), bench(dir, circuit), bench(dir, post));
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, "NotIncluded"), r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, result_line), r.second);
}
}

// Teleportation (QIL Fig. 9) on |0>, |1> and |+>.
BOOST_AUTO_TEST_CASE(teleport_circuit_is_valid) {
    for (const char* t : {"0", "1", "plus"})
        expect_valid("teleport", std::string("pre_") + t + ".hsl", "circuit.qasm",
                     std::string("post_") + t + ".hsl", "Result: VALID (4 gates)");
}

// The buggy version swaps the X and Z corrections and must be rejected on all three inputs.
BOOST_AUTO_TEST_CASE(teleport_buggy_is_invalid) {
    for (const char* t : {"0", "1", "plus"})
        expect_invalid("teleport", std::string("pre_") + t + ".hsl", "buggy.qasm",
                       std::string("post_") + t + ".hsl", "Result: INVALID (4 gates)");
}

BOOST_AUTO_TEST_CASE(rus_circuit_is_valid) {
    expect_valid("rus", "pre.hsl", "circuit.qasm", "post.hsl", "Result: VALID (9 gates)");
}

BOOST_AUTO_TEST_CASE(rus_buggy_is_invalid) {
    expect_invalid("rus", "pre.hsl", "buggy.qasm", "post.hsl", "Result: INVALID (8 gates)");
}

// HHL as a repeat-until-success loop: a concrete zero state and the set of all basis states.
BOOST_AUTO_TEST_CASE(hhl_pre_zero_is_valid) {
    expect_valid("hhl_pre_zero", "pre.hsl", "circuit.qasm", "post.hsl", "Result: VALID (71 gates)");
}

BOOST_AUTO_TEST_CASE(hhl_pre_all_is_valid) {
    expect_valid("hhl_pre_all", "pre.hsl", "circuit.qasm", "post.hsl", "Result: VALID (75 gates)");
}
