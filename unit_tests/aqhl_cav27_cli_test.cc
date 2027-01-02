#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE AqhlCav27Cli
#include <boost/test/unit_test.hpp>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <regex>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <sys/wait.h>
#include <unistd.h>
#ifndef AUTOQ_CLI_PATH
#define AUTOQ_CLI_PATH "autoq"
#endif
#ifndef AUTOQ_SOURCE_DIR
#define AUTOQ_SOURCE_DIR "."
#endif

// aqhl on the CAV27 benchmarks (benchmarks/CAV27): teleport, rus and hhl, plus
// hhl_pre_zero from benchmarks/all. Correct circuits are VALID (exit code 0); buggy circuits are
// INVALID (exit code 2). Teleport and rus are symbolic: the input amplitudes a and b
// are shared by pre and post, so they exercise the symbolic span inclusion path, which
// prints an "SMT calls:" line. The other benchmarks are concrete.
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
    std::pair<int, std::string> aqhl(const std::string& pre, const std::string& circuit, const std::string& post,
                                     const std::string& flags = "") const {
        const char* override_path = std::getenv("AUTOQ_TEST_CLI");
        const std::string cli = override_path ? override_path : AUTOQ_CLI_PATH;
        const auto output = (directory / "output.txt").string();
        const auto cmd = quote(cli) + " aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(post) +
                         flags + " >" + quote(output) + " 2>&1";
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
                  const std::string& post, const std::string& result_line, bool symbolic = false) {
    Run run;
    const auto r = run.aqhl(bench(dir, pre), bench(dir, circuit), bench(dir, post));
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, result_line), r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, "SMT calls:") == symbolic, r.second);
}
void expect_invalid(const std::string& dir, const std::string& pre, const std::string& circuit,
                    const std::string& post, const std::string& result_line, bool symbolic = false) {
    Run run;
    const auto r = run.aqhl(bench(dir, pre), bench(dir, circuit), bench(dir, post));
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, "NotIncluded"), r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, result_line), r.second);
    BOOST_CHECK_MESSAGE(contains(r.second, "SMT calls:") == symbolic, r.second);
}
}

// Teleportation (QIL Fig. 9) for every message a|0> + b|1>.
BOOST_AUTO_TEST_CASE(teleport_circuit_is_valid) {
    expect_valid("teleport", "pre.hsl", "circuit.qasm", "post.hsl", "Result: VALID (4 gates)", true);
}

// The buggy version swaps the X and Z corrections and must be rejected.
BOOST_AUTO_TEST_CASE(teleport_buggy_is_invalid) {
    expect_invalid("teleport", "pre.hsl", "buggy.qasm", "post.hsl", "Result: INVALID (4 gates)", true);
}

// Repeat until success (QIL Fig. 12) for every input a|0> + b|1> of the second qubit.
BOOST_AUTO_TEST_CASE(rus_circuit_is_valid) {
    expect_valid("rus", "pre.hsl", "circuit.qasm", "post.hsl", "Result: VALID (9 gates)", true);
}

BOOST_AUTO_TEST_CASE(rus_buggy_is_invalid) {
    expect_invalid("rus", "pre.hsl", "buggy.qasm", "post.hsl", "Result: INVALID (8 gates)", true);
}

// With symbolic amplitudes a loop runs 2^n rounds without a fixpoint check.
BOOST_AUTO_TEST_CASE(symbolic_loops) {
    Run run;
    const auto write = [&run](const std::string& name, const std::string& text) {
        const auto path = (run.directory / name).string();
        std::ofstream(path) << text;
        return path;
    };
    const auto state = [&write](const std::string& name, const std::string& set) {
        return write(name, "Extended Dirac\n{" + set + "}\n");
    };
    const auto head = [](int qubits) {
        return "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[" + std::to_string(qubits) + "] qb;\nbit[1] outcome;\n";
    };
    const auto check = [&run](const std::string& pre, const std::string& circuit, const std::string& post, int code) {
        for (const std::string flags : {"", " --proof-tree"}) {
            const auto r = run.aqhl(pre, circuit, post, flags);
            BOOST_CHECK_MESSAGE(r.first == code, circuit + " " + post + flags + "\n" + r.second);
        }
    };

    // The identity instead of V, and V with the wrong sign.
    const std::string rus = bench("rus", "circuit.qasm");
    check(bench("rus", "pre.hsl"), rus, bench("rus", "pre.hsl"), 2);
    check(bench("rus", "pre.hsl"), rus, state("sign.hsl", "(a - i*sqrt2*b)|00> + (b - i*sqrt2*a)|01>"), 2);
    const auto tree = run.aqhl(bench("rus", "pre.hsl"), rus, bench("rus", "post.hsl"), " --proof-tree");
    BOOST_CHECK_MESSAGE(contains(tree.second, "(4 rounds)"), tree.second);
    BOOST_CHECK_MESSAGE(contains(tree.second, "by the dimension bound 2^n"), tree.second);

    // The body permutes the basis states of qb[0..2] with an orbit of length 7.
    // All seven must be found: leaving out any of them in the postcondition is an error.
    const std::pair<std::size_t, std::size_t> gates[] = {{0, 1}, {1, 2}, {2, 0}};
    std::string body;
    for (const auto& [c, t] : gates)
        body += "cx qb[" + std::to_string(c) + "], qb[" + std::to_string(t) + "];\n";
    std::vector<std::string> reachable;
    std::string bits = "100";
    do {
        reachable.push_back(bits);
        for (const auto& [c, t] : gates)
            if (bits[c] == '1') bits[t] = bits[t] == '1' ? '0' : '1';
    } while (bits != "100");
    BOOST_REQUIRE_EQUAL(reachable.size(), 7U);
    const auto orbit = write("orbit.qasm", head(4) + "outcome[0] = measure qb[3];\nwhile (outcome[0]) {\n" + body +
                             "h qb[3];\noutcome[0] = measure qb[3];\n}\n");
    const auto orbit_pre = state("orbit_pre.hsl", "a|1001>");
    for (std::size_t skip = 0; skip <= reachable.size(); ++skip) {
        std::string set;
        for (std::size_t k = 0; k < reachable.size(); ++k)
            if (k != skip) set += (set.empty() ? "|" : ", |") + reachable[k] + "0>";
        check(orbit_pre, orbit, state("orbit_post.hsl", set), skip == reachable.size() ? 0 : 2);
    }

    // The inner loop ends with qb[1] = 0, the outer one with qb[0] = 0.
    const auto nested = write("nested.qasm", head(2) +
        "h qb[0];\noutcome[0] = measure qb[0];\nwhile (outcome[0]) {\nh qb[1];\noutcome[0] = measure qb[1];\n"
        "while (outcome[0]) {\nh qb[1];\noutcome[0] = measure qb[1];\n}\nh qb[0];\noutcome[0] = measure qb[0];\n}\n");
    const auto nested_pre = state("nested_pre.hsl", "a|00>");
    check(nested_pre, nested, state("zero.hsl", "|00>"), 0);
    check(nested_pre, nested, state("one.hsl", "|01>"), 2);
}

// HHL as a repeat-until-success loop: a concrete zero state and the set of all basis states.
BOOST_AUTO_TEST_CASE(hhl_pre_zero_is_valid) {
    expect_valid("../all/hhl_pre_zero", "pre.hsl", "circuit.qasm", "post.hsl", "Result: VALID (71 gates)");
}

BOOST_AUTO_TEST_CASE(hhl_is_valid) {
    expect_valid("hhl", "pre.hsl", "circuit.qasm", "post.hsl", "Result: VALID (75 gates)");
}

// The loop applies eight cx gates, which permute the basis states of qb[0..6] with
// an orbit of length 93 from |1000000>, and then h to the guard. The invariant
// needs 93 growth steps. The postcondition without the last of the 93 reachable
// states is violated, so stopping early would miss the error.
BOOST_AUTO_TEST_CASE(long_loop_reaches_its_fixpoint) {
    const std::pair<std::size_t, std::size_t> gates[] = {{1, 2}, {2, 3}, {6, 4}, {4, 0}, {0, 1}, {5, 6}, {3, 5}, {5, 4}};
    std::string body;
    for (const auto& [c, t] : gates)
        body += "cx qb[" + std::to_string(c) + "], qb[" + std::to_string(t) + "];\n";
    const std::string first = "1000000";
    std::vector<std::string> reachable;
    std::string bits = first;
    do {
        reachable.push_back(bits);
        for (const auto& [c, t] : gates)
            if (bits[c] == '1') bits[t] = bits[t] == '1' ? '0' : '1';
    } while (bits != first);
    BOOST_REQUIRE_EQUAL(reachable.size(), 93U);

    Run run;
    const auto write = [&run](const std::string& name, const std::string& text) {
        const auto path = (run.directory / name).string();
        std::ofstream(path) << text;
        return path;
    };
    const auto set_of = [](const std::vector<std::string>& registers) {
        std::string text;
        for (const auto& r : registers) text += (text.empty() ? "|" : ", |") + r + "0>";
        return "Extended Dirac\n{" + text + "}\n";
    };
    const auto pre = write("pre.hsl", "Extended Dirac\n{|" + first + "1>}\n");
    const auto circuit = write("circuit.qasm",
        "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[8] qb;\nbit[1] outcome;\n"
        "outcome[0] = measure qb[7];\nwhile (outcome[0]) {\n" + body +
        "h qb[7];\noutcome[0] = measure qb[7];\n}\n");
    const auto good = write("good.hsl", set_of(reachable));
    reachable.pop_back();
    const auto bad = write("bad.hsl", set_of(reachable));
    const auto valid = run.aqhl(pre, circuit, good, " --proof-tree");
    BOOST_CHECK_MESSAGE(valid.first == 0, valid.second);
    BOOST_CHECK_MESSAGE(contains(valid.second, "(93 growth steps)"), valid.second);
    const auto invalid = run.aqhl(pre, circuit, bad);
    BOOST_CHECK_MESSAGE(invalid.first == 2, invalid.second);
}

// --timing prints the peak memory and the times for every verdict; other + execution + inclusion = total.
// Without the flag both lines are absent.
BOOST_AUTO_TEST_CASE(timing_is_printed_for_every_verdict) {
    struct Case { std::string dir, circuit, flags, result; int code; };
    const Case cases[] = {
        {"rus", "circuit.qasm", "", "Result: VALID", 0},
        {"rus", "buggy.qasm", "", "Result: INVALID", 2},
        {"teleport", "circuit.qasm", "", "Result: VALID", 0},
        {"teleport", "buggy.qasm", "", "Result: INVALID", 2},
        {"hhl", "circuit.qasm", " --max-search-steps 1", "Result: INCONCLUSIVE", 3},
    };
    const std::regex line("Memory: [1-9][0-9]*MB\\nTiming: other ([0-9]+)\\.([0-9]{6})s, execution ([0-9]+)\\.([0-9]{6})s, "
                          "inclusion ([0-9]+)\\.([0-9]{6})s, total ([0-9]+)\\.([0-9]{6})s\nResult: ");
    for (const auto& c : cases) {
        Run run;
        const auto r = run.aqhl(bench(c.dir, "pre.hsl"), bench(c.dir, c.circuit), bench(c.dir, "post.hsl"), c.flags + " --timing");
        BOOST_CHECK_MESSAGE(r.first == c.code, r.second);
        BOOST_CHECK_MESSAGE(contains(r.second, c.result), r.second);
        std::smatch m;
        BOOST_REQUIRE_MESSAGE(std::regex_search(r.second, m, line), r.second);
        const auto us = [&m](std::size_t k) { return std::stoll(m[k].str()) * 1000000 + std::stoll(m[k + 1].str()); };
        BOOST_CHECK_EQUAL(us(1) + us(3) + us(5), us(7));
        BOOST_CHECK_MESSAGE(us(3) > 0 && us(5) > 0, r.second);
    }
    Run run;
    const auto r = run.aqhl(bench("rus", "pre.hsl"), bench("rus", "circuit.qasm"), bench("rus", "post.hsl"));
    BOOST_CHECK_MESSAGE(!contains(r.second, "Timing:") && !contains(r.second, "Memory:"), r.second);
}

// The postcondition is tried with set inclusion first, then with span inclusion.
// The verdict must not depend on that, nor on building the proof tree or pruning.
// The reason printed in the proof tree tells which check discharged it.
BOOST_AUTO_TEST_CASE(options_do_not_change_the_verdict) {
    Run run;
    const auto write = [&run](const std::string& name, const std::string& text) {
        const auto path = (run.directory / name).string();
        std::ofstream(path) << text;
        return path;
    };
    const std::string head = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] qb;\nbit[1] outcome;\n";
    const auto zero = write("zero.hsl", "Extended Dirac\n{|00>}\n");
    const auto basis = write("basis.hsl", "Extended Dirac\n{|00>, |01>, |10>, |11>}\n");
    const auto partial = write("partial.hsl", "Extended Dirac\n{|00>, |01>, |10>}\n");
    const auto plus = write("plus.hsl", "Extended Dirac\n{2|00> + 2|01> + 2|10> + 2|11>}\n");
    const auto upper = write("upper.hsl", "Extended Dirac\n{|00>, |01>}\n");
    const auto symbolic = write("symbolic.hsl", "Extended Dirac\n{a|00> + b|01>}\n");
    const auto h = write("h.qasm", head + "h qb[0];\nh qb[1];\n");
    // The if leaves qb[0] = 0 and both values of qb[1].
    const auto branch = write("if.qasm", head + "h qb[0];\noutcome[0] = measure qb[0];\n"
                              "if (outcome[0]) {\nx qb[0];\nx qb[1];\n}\n");
    // The inner loop ends with qb[1] = 0, the outer one with qb[0] = 0.
    const auto nested = write("nested.qasm", head +
        "h qb[0];\noutcome[0] = measure qb[0];\nwhile (outcome[0]) {\nh qb[1];\noutcome[0] = measure qb[1];\n"
        "while (outcome[0]) {\nh qb[1];\noutcome[0] = measure qb[1];\n}\nh qb[0];\noutcome[0] = measure qb[0];\n}\n");
    const auto orthogonal = write("orthogonal.hsl", "Extended Dirac\n{|01>}\n");
    const std::string rus = bench("rus", "circuit.qasm"), rus_post = bench("rus", "post.hsl");
    struct Case { std::string pre, circuit, post; int code; std::string limits; bool by_set; };
    const Case cases[] = {
        {zero, h, plus, 0, "", true},       // equal up to a scalar
        {zero, h, basis, 0, "", false},     // in the span but not in the set
        {zero, h, partial, 2, "", false},
        {zero, branch, upper, 0, "", true},
        {zero, branch, zero, 2, "", false},
        {zero, nested, zero, 0, "", true},
        {zero, nested, orthogonal, 2, "", false},
        {zero, nested, zero, 3, " --max-search-steps 1", true},
        {symbolic, rus, rus_post, 0, "", false},
        {symbolic, rus, symbolic, 2, "", false},
    };
    for (const auto& c : cases) {
        for (const std::string flags : {"", " --no-post-set-check", " --no-prune", " --no-post-set-check --no-prune"}) {
            const auto plain = run.aqhl(c.pre, c.circuit, c.post, c.limits + flags);
            const auto tree = run.aqhl(c.pre, c.circuit, c.post, c.limits + flags + " --proof-tree");
            BOOST_CHECK_MESSAGE(plain.first == c.code, c.circuit + flags + "\n" + plain.second);
            BOOST_CHECK_MESSAGE(tree.first == c.code, c.circuit + flags + "\n" + tree.second);
            const bool set_used = contains(tree.second, "set inclusion");
            BOOST_CHECK_MESSAGE(set_used == (c.by_set && !contains(flags, "set-check")), c.circuit + flags + "\n" + tree.second);
        }
    }
}

#ifdef __linux__
// Under an address-space limit, a failed allocation is reported instead of
// aborting. Checking Grover 14 with span inclusion only needs about 3 GB.
BOOST_AUTO_TEST_CASE(out_of_memory_is_reported) {
    Run run;
    const char* override_path = std::getenv("AUTOQ_TEST_CLI");
    const std::string cli = override_path ? override_path : AUTOQ_CLI_PATH;
    const auto output = (run.directory / "output.txt").string();
    const auto cmd = "ulimit -v 1000000; " + quote(cli) + " aqhl " + quote(bench("grover/14", "pre.hsl")) + " " +
                     quote(bench("grover/14", "circuit.qasm")) + " " + quote(bench("grover/14", "post.hsl")) +
                     " --no-post-set-check >" + quote(output) + " 2>&1";
    const int status = std::system(cmd.c_str());
    std::ifstream f(output);
    const std::string text((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>{});
    BOOST_CHECK_MESSAGE(WIFEXITED(status) && WEXITSTATUS(status) == 3, text);
    BOOST_CHECK_MESSAGE(contains(text, "Result: OOM (out of memory)"), text);
}
#endif
