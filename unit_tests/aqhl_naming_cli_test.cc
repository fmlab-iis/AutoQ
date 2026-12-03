#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE AqhlNamingCli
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
        auto pattern = (std::filesystem::temp_directory_path() / "autoq-aqhl-name-XXXXXX").string();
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
std::pair<int, std::string> check(const Files& f, const std::string& pre, const std::string& circuit, const std::string& post) {
    return f.run("aqhl " + quote(f.write("pre.hsl", pre)) + " " + quote(f.write("circuit.qasm", circuit)) + " " +
                 quote(f.write("post.hsl", post)));
}
void expect_valid(const std::string& pre, const std::string& circuit, const std::string& post) {
    Files f;
    auto r = check(f, pre, circuit, post);
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
void expect_invalid(const std::string& pre, const std::string& circuit, const std::string& post) {
    Files f;
    auto r = check(f, pre, circuit, post);
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
void expect_error(const std::string& pre, const std::string& circuit, const std::string& post, const std::string& message) {
    Files f;
    auto r = check(f, pre, circuit, post);
    BOOST_CHECK_MESSAGE(r.first == 1, r.second);
    BOOST_CHECK(contains(r.second, message));
}
const std::string kTwoRegs = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] a;
qubit[1] b;
)QASM";
const std::string kNamedZero = R"HSL(Extended Dirac
{|0>}a ⊗ {|0>}b
)HSL";
const std::string kNamedOneOnA = R"HSL(Extended Dirac
{|1>}a ⊗ {|0>}b
)HSL";
}
// a is declared first, so x a[0] flips the first qubit of the flattened state.
BOOST_AUTO_TEST_CASE(named_registers_match_declaration_order) {
    expect_valid(kNamedZero, kTwoRegs + "x a[0];\n", kNamedOneOnA);
}
// The factors are written b then a. Reordering to the declaration puts a first,
// so the same x a[0] still yields a=1, b=0.
BOOST_AUTO_TEST_CASE(factor_order_is_reordered_to_the_declaration) {
    const std::string pre = "Extended Dirac\n{|0>}b ⊗ {|0>}a\n";
    const std::string post = "Extended Dirac\n{|0>}b ⊗ {|1>}a\n";
    expect_valid(pre, kTwoRegs + "x a[0];\n", post);
}
// The post that would be right if the written order were kept (b flipped) is rejected.
BOOST_AUTO_TEST_CASE(written_factor_order_is_not_the_qubit_order) {
    const std::string pre = "Extended Dirac\n{|0>}b ⊗ {|0>}a\n";
    const std::string post = "Extended Dirac\n{|1>}b ⊗ {|0>}a\n";
    expect_invalid(pre, kTwoRegs + "x a[0];\n", post);
}
// {|0>} ⊗ {|1>}q names both factors q. With no gates it is the same state as {|0>}q ⊗ {|1>}q.
BOOST_AUTO_TEST_CASE(unnamed_factor_inherits_the_following_name) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] q;\n";
    expect_valid("Extended Dirac\n{|0>} ⊗ {|1>}q\n", circuit, "Extended Dirac\n{|0>}q ⊗ {|1>}q\n");
}
// measure a[0] on |10> (a=1, b=0) takes the then-branch and x a[0] leaves |00>.
BOOST_AUTO_TEST_CASE(measure_if_uses_the_named_qubit) {
    const std::string circuit = kTwoRegs + "bit r;\nr = measure a[0];\nif (r) {\n    x a[0];\n}\n";
    expect_valid("Extended Dirac\n{|1>}a ⊗ {|0>}b\n", circuit, "Extended Dirac\n{|0>}a ⊗ {|0>}b\n");
}
// measure b[0] sees 0, so the then-branch does not run and a stays 1.
BOOST_AUTO_TEST_CASE(measure_if_on_the_other_register_is_rejected) {
    const std::string circuit = kTwoRegs + "bit r;\nr = measure b[0];\nif (r) {\n    x a[0];\n}\n";
    expect_invalid("Extended Dirac\n{|1>}a ⊗ {|0>}b\n", circuit, "Extended Dirac\n{|0>}a ⊗ {|0>}b\n");
}
// reset a[0] clears a and leaves b at 1.
BOOST_AUTO_TEST_CASE(reset_uses_the_named_qubit) {
    expect_valid("Extended Dirac\n{|1>}a ⊗ {|1>}b\n", kTwoRegs + "reset a[0];\n", "Extended Dirac\n{|0>}a ⊗ {|1>}b\n");
}
// reset b[0] clears b instead, so a is still 1.
BOOST_AUTO_TEST_CASE(reset_on_the_other_register_is_rejected) {
    expect_invalid("Extended Dirac\n{|1>}a ⊗ {|1>}b\n", kTwoRegs + "reset b[0];\n", "Extended Dirac\n{|0>}a ⊗ {|1>}b\n");
}
// The while line has no "//" comment. Measuring a (1) enters, x a[0] makes it 0, and the next measure exits.
BOOST_AUTO_TEST_CASE(while_without_invariant_comment_uses_the_named_qubit) {
    const std::string circuit =
        kTwoRegs + "bit r;\nr = measure a[0];\nwhile (r) {\n    x a[0];\n    r = measure a[0];\n}\n";
    expect_valid("Extended Dirac\n{|1>}a ⊗ {|0>}b\n", circuit, "Extended Dirac\n{|0>}a ⊗ {|0>}b\n");
}
// Measuring b (0) never enters, so a stays 1.
BOOST_AUTO_TEST_CASE(while_on_the_other_register_is_rejected) {
    const std::string circuit =
        kTwoRegs + "bit r;\nr = measure b[0];\nwhile (r) {\n    x a[0];\n    r = measure b[0];\n}\n";
    expect_invalid("Extended Dirac\n{|1>}a ⊗ {|0>}b\n", circuit, "Extended Dirac\n{|0>}a ⊗ {|0>}b\n");
}
// f is declared before q, so q[0], q[1], q[2] are global 1, 2, 3. Inside {|sts>} those are s, t, s.
// measure q[1] therefore measures t, and x q[1] when t is 1 leaves {|s0s>}.
BOOST_AUTO_TEST_CASE(named_sts_measure_follows_the_internal_permutation) {
    const std::string circuit =
        "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] f;\nqubit[3] q;\nbit r;\n"
        "r = measure q[1];\nif (r) {\n    x q[1];\n}\n";
    expect_valid("Extended Dirac\n{|0>}f ⊗ {|sts> : |s|=1, |t|=1}q\n", circuit,
                 "Extended Dirac\n{|0>}f ⊗ {|s0s> : |s|=1}q\n");
}
// measure q[2] measures an s. Flipping t only when that s is 1 does not force t to 0.
BOOST_AUTO_TEST_CASE(named_sts_measure_of_another_qubit_is_rejected) {
    const std::string circuit =
        "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] f;\nqubit[3] q;\nbit r;\n"
        "r = measure q[2];\nif (r) {\n    x q[1];\n}\n";
    expect_invalid("Extended Dirac\n{|0>}f ⊗ {|sts> : |s|=1, |t|=1}q\n", circuit,
                   "Extended Dirac\n{|0>}f ⊗ {|s0s> : |s|=1}q\n");
}
// reset q[1] resets t.
BOOST_AUTO_TEST_CASE(named_sts_reset_follows_the_internal_permutation) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] f;\nqubit[3] q;\nreset q[1];\n";
    expect_valid("Extended Dirac\n{|0>}f ⊗ {|sts> : |s|=1, |t|=1}q\n", circuit,
                 "Extended Dirac\n{|0>}f ⊗ {|s0s> : |s|=1}q\n");
}
// reset q[2] resets an s and leaves t unchanged.
BOOST_AUTO_TEST_CASE(named_sts_reset_of_another_qubit_is_rejected) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] f;\nqubit[3] q;\nreset q[2];\n";
    expect_invalid("Extended Dirac\n{|0>}f ⊗ {|sts> : |s|=1, |t|=1}q\n", circuit,
                   "Extended Dirac\n{|0>}f ⊗ {|s0s> : |s|=1}q\n");
}
BOOST_AUTO_TEST_CASE(unknown_qubit_name_is_rejected) {
    expect_error("Extended Dirac\n{|0>}z\n", "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] a;\n",
                 "Extended Dirac\n{|0>}z\n", "Unknown qubit name \"z\".");
}
BOOST_AUTO_TEST_CASE(register_width_must_match_the_circuit) {
    expect_error("Extended Dirac\n{|0>}a\n", "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] a;\n",
                 "Extended Dirac\n{|0>}a\n", "Register \"a\" has 2 qubits in the circuit but 1 in the specification.");
}
// After reordering, pre is named a, b and post is named a, c.
BOOST_AUTO_TEST_CASE(pre_and_post_name_sequences_must_agree) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] a;\nqubit[1] b;\nqubit[1] c;\n";
    expect_error("Extended Dirac\n{|0>}a ⊗ {|0>}b\n", circuit, "Extended Dirac\n{|0>}a ⊗ {|0>}c\n",
                 "There are two *.hsl files not aligned!");
}
BOOST_AUTO_TEST_CASE(a_named_file_and_an_unnamed_file_are_not_aligned) {
    expect_error("Extended Dirac\n{|0>}a\n", "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] a;\n",
                 "Extended Dirac\n{|0>}\n", "There are two *.hsl files not aligned!");
}

// ---- Combinations: names with reordering, powers and unions ----
namespace {
const std::string kFq = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] f;\nqubit[3] q;\n";
const std::string kSts = "{|sts> : |s|=1, |t|=1}q";
const std::string kS0s = "{|s0s> : |s|=1}q";
}
// The factors are written q then f; reordering puts f first, so the layout is the one of
// the f-then-q tests above. measure q[1] is t.
BOOST_AUTO_TEST_CASE(reordered_sts_measure_follows_the_internal_permutation) {
    const std::string circuit = kFq + "bit r;\nr = measure q[1];\nif (r) {\n    x q[1];\n}\n";
    expect_valid("Extended Dirac\n" + kSts + " ⊗ {|0>}f\n", circuit, "Extended Dirac\n" + kS0s + " ⊗ {|0>}f\n");
}
// measure q[2] is an s, so the post {|s0s>} is not reached.
BOOST_AUTO_TEST_CASE(reordered_sts_measure_of_another_qubit_is_rejected) {
    const std::string circuit = kFq + "bit r;\nr = measure q[2];\nif (r) {\n    x q[1];\n}\n";
    expect_invalid("Extended Dirac\n" + kSts + " ⊗ {|0>}f\n", circuit, "Extended Dirac\n" + kS0s + " ⊗ {|0>}f\n");
}
// reset q[1] resets t.
BOOST_AUTO_TEST_CASE(reordered_sts_reset_follows_the_internal_permutation) {
    expect_valid("Extended Dirac\n" + kSts + " ⊗ {|0>}f\n", kFq + "reset q[1];\n",
                 "Extended Dirac\n" + kS0s + " ⊗ {|0>}f\n");
}
// reset q[2] resets an s, which does not give {|s0s>}.
BOOST_AUTO_TEST_CASE(reordered_sts_reset_of_another_qubit_is_rejected) {
    expect_invalid("Extended Dirac\n" + kSts + " ⊗ {|0>}f\n", kFq + "reset q[2];\n",
                   "Extended Dirac\n" + kS0s + " ⊗ {|0>}f\n");
}
// {|0>}^2 q is {|0>}q ⊗ {|0>}q, which is |00> on qubit[2] q. x q[1] gives |01>.
BOOST_AUTO_TEST_CASE(power_name_covers_the_repeated_factors) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] q;\nx q[1];\n";
    expect_valid("Extended Dirac\n{|0>}^2 q\n", circuit, "Extended Dirac\n{|0>}q ⊗ {|1>}q\n");
}
// |10> is not the result of x q[1] on |00>.
BOOST_AUTO_TEST_CASE(power_name_with_the_wrong_post_is_rejected) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] q;\nx q[1];\n";
    expect_invalid("Extended Dirac\n{|0>}^2 q\n", circuit, "Extended Dirac\n{|1>}q ⊗ {|0>}q\n");
}
// p has two qubits and r has one. x p[1]; x r[0] gives p=01, r=1.
BOOST_AUTO_TEST_CASE(power_name_next_to_another_register) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] p;\nqubit[1] r;\nx p[1];\nx r[0];\n";
    expect_valid("Extended Dirac\n{|0>}^2 p ⊗ {|0>}r\n", circuit, "Extended Dirac\n{|0>}p ⊗ {|1>}p ⊗ {|1>}r\n");
    expect_invalid("Extended Dirac\n{|0>}^2 p ⊗ {|0>}r\n", circuit, "Extended Dirac\n{|1>}p ⊗ {|0>}p ⊗ {|1>}r\n");
}
// The union names a, and b follows. Before: a in {0,1}, b=0. x b[0] gives b=1.
BOOST_AUTO_TEST_CASE(union_name_followed_by_another_factor) {
    const std::string pre = "Extended Dirac\n{|0>} ∪ {|1>}a ⊗ {|0>}b\n";
    expect_valid(pre, kTwoRegs + "x b[0];\n", "Extended Dirac\n{|0>} ∪ {|1>}a ⊗ {|1>}b\n");
}
// b stays 0 in this post, but x b[0] makes it 1.
BOOST_AUTO_TEST_CASE(union_name_with_the_wrong_post_is_rejected) {
    const std::string pre = "Extended Dirac\n{|0>} ∪ {|1>}a ⊗ {|0>}b\n";
    expect_invalid(pre, kTwoRegs + "x b[0];\n", "Extended Dirac\n{|0>} ∪ {|1>}a ⊗ {|0>}b\n");
}
// Three registers written c, a, b are reordered to a, b, c. x c[0] flips only c.
BOOST_AUTO_TEST_CASE(three_registers_written_in_another_order) {
    const std::string circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[1] a;\nqubit[1] b;\nqubit[1] c;\nx c[0];\n";
    const std::string pre = "Extended Dirac\n{|0>}c ⊗ {|0>}a ⊗ {|0>}b\n";
    expect_valid(pre, circuit, "Extended Dirac\n{|1>}c ⊗ {|0>}a ⊗ {|0>}b\n");
    expect_invalid(pre, circuit, "Extended Dirac\n{|0>}c ⊗ {|1>}a ⊗ {|0>}b\n");
}
// Written order b then a. a=1, b=0, so measure a[0] gives 1 and x b[0] sets b=1.
BOOST_AUTO_TEST_CASE(measure_on_a_reordered_register_pair) {
    const std::string circuit = kTwoRegs + "bit r;\nr = measure a[0];\nif (r) {\n    x b[0];\n}\n";
    const std::string pre = "Extended Dirac\n{|0>}b ⊗ {|1>}a\n";
    expect_valid(pre, circuit, "Extended Dirac\n{|1>}b ⊗ {|1>}a\n");
    expect_invalid(pre, circuit, "Extended Dirac\n{|0>}b ⊗ {|1>}a\n");
}
