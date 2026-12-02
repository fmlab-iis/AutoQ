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
const std::string kPre = R"QASM(Constants
c1 := 1
Extended Dirac
{c1 |00>}
)QASM";
const std::string kPostRight = R"QASM(Constants
c1 := 1
Extended Dirac
{c1 |11>}
)QASM";
const std::string kPostWrong = R"QASM(Constants
c1 := 1
Extended Dirac
{c1 |10>}
)QASM";
const std::string kCircuit = R"QASM(OPENQASM 2.0;
include "qelib1.inc";
qreg q[2];
x q[0];
cx q[0], q[1];
)QASM";
const std::string kOneQubitSet = R"QASM(Extended Dirac
{|0>, |1>}
)QASM";
const std::string kOneQubitZero = R"QASM(Extended Dirac
{|0>}
)QASM";
const std::string kOneQubitOne = R"QASM(Extended Dirac
{|1>}
)QASM";
const std::string kTwoQubitTop = R"QASM(Extended Dirac
{|10>, |11>}
)QASM";
const std::string kTwoQubitLow = R"QASM(Extended Dirac
{|00>, |01>}
)QASM";
const std::string kTwoQubitZero = R"QASM(Extended Dirac
{|00>}
)QASM";
const std::string kTwoQubitZeroOne = R"QASM(Extended Dirac
{|01>}
)QASM";
const std::string kTwoQubitOneZero = R"QASM(Extended Dirac
{|10>}
)QASM";
const std::string kTwoQubitOneOne = R"QASM(Extended Dirac
{|11>}
)QASM";
const std::string kTwoQubitBell = R"QASM(Extended Dirac
{|00>, |11>}
)QASM";
const std::string kTwoQubitBellWrong = R"QASM(Extended Dirac
{|00>, |10>}
)QASM";
const std::string kThreeQubitZero = R"QASM(Extended Dirac
{|000>}
)QASM";
const std::string kThreeQubitLast = R"QASM(Extended Dirac
{|001>}
)QASM";
const std::string kThreeQubitAll = R"QASM(Extended Dirac
{|111>}
)QASM";
const std::string kIfElseOwnLine = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] qb;
bit[1] outcome;

outcome[0] = measure qb[0];
if (outcome[0]) {
    x qb[0];
}
else {
    x qb[0];
}
)QASM";
const std::string kIfElseSameLine = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] qb;
bit[1] outcome;

outcome[0] = measure qb[0];
if (outcome[0]) {
    x qb[0];
} else {
    x qb[0];
}
)QASM";
const std::string kForLoop = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] qb;

for int i in [0:1] {
    h qb[0];
}
)QASM";
const std::string kResetOne = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] qb;

reset qb[0];
)QASM";
const std::string kResetEntangled = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

h qb[0];
cx qb[0], qb[1];
reset qb[0];
)QASM";
const std::string kResetRegister = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

reset qb;
)QASM";
const std::string kResetHardware = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] qb;

reset $0;
)QASM";
const std::string kRegsX = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;
qubit[1] q;

x q[0];
)QASM";
const std::string kRegsCx = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;
qubit[1] q;

x p[0];
cx p[0], q[0];
)QASM";
const std::string kRegsResetP = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;
qubit[1] q;

x p[0];
x q[0];
reset p;
)QASM";
const std::string kRegsWideResetP = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] p;
qubit[1] q;

x p[0];
x p[1];
x q[0];
reset p;
)QASM";
const std::string kRegsMeasure = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;
qubit[1] q;
bit[1] outcome;

outcome[0] = measure q[0];
if (outcome[0]) {
    x p[0];
}
)QASM";
const std::string kRegsUnknown = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;
qubit[1] q;

h r[0];
)QASM";
const std::string kRegsRange = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;
qubit[1] q;

x p[1];
)QASM";
const std::string kRegsTooFew = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;

x p[0];
)QASM";
const std::string kRegsTwice = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] p;
qubit[1] p;

x p[0];
)QASM";
const std::string kCryThird = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
cry(pi/3) qb[0], qb[1];
cry(pi/3) qb[0], qb[1];
cry(pi/3) qb[0], qb[1];
)QASM";
const std::string kCryTwice = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
cry(pi/3) qb[0], qb[1];
cry(pi/3) qb[0], qb[1];
)QASM";
const std::string kCryPi = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
cry(pi) qb[0], qb[1];
)QASM";
const std::string kCtrlX = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
ctrl @ x qb[0], qb[1];
)QASM";
const std::string kCtrlRxPi = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
ctrl @ rx(pi) qb[0], qb[1];
)QASM";
const std::string kCrxIdle = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

crx(pi/2) qb[0], qb[1];
)QASM";
const std::string kCrxActive = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
crx(pi/2) qb[0], qb[1];
)QASM";
const std::string kCpPi = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
h qb[1];
cp(pi) qb[0], qb[1];
h qb[1];
)QASM";
const std::string kCpHalfPi = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

x qb[0];
h qb[1];
cp(pi/2) qb[0], qb[1];
h qb[1];
)QASM";
const std::string kPhasePi = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] qb;

h qb[0];
p(pi) qb[0];
h qb[0];
)QASM";
const std::string kPhaseQuarterFour = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[1] qb;

h qb[0];
p(pi/4) qb[0];
p(pi/4) qb[0];
p(pi/4) qb[0];
p(pi/4) qb[0];
h qb[0];
)QASM";
const std::string kBadAngle = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

cry(pi/5) qb[0], qb[1];
)QASM";
const std::string kBadMultiControl = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

ctrl(2) @ x qb[0], qb[1];
)QASM";
const std::string kBadCtrlGate = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

ctrl @ foo qb[0], qb[1];
)QASM";
const std::string kBadOperands = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

cry(pi) qb[0];
)QASM";
const std::string kWhileNoComment = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;
bit[2] outcome;

h qb[0];
cx qb[0], qb[1];
outcome[0] = measure qb[0];
while (!outcome[0]) {
    x qb[0];
    h qb[0];
    cx qb[0], qb[1];
    outcome[0] = measure qb[0];
}
)QASM";
const std::string kWhileMissingInvariant = R"QASM(OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;
bit[2] outcome;

h qb[0];
cx qb[0], qb[1];
outcome[0] = measure qb[0];
while (!outcome[0]) { // missing_invariant.hsl
    x qb[0];
    h qb[0];
    cx qb[0], qb[1];
    outcome[0] = measure qb[0];
}
)QASM";
std::string bench(const std::string& name, const std::string& file) {
    return std::string(AUTOQ_SOURCE_DIR) + "/benchmarks/all/control_mini/" + name + "/" + file;
}
std::string bench_args(const std::string& name) {
    return quote(bench(name, "pre.hsl")) + " " + quote(bench(name, "circuit.qasm")) + " " +
           quote(bench(name, "post.hsl"));
}
bool contains(const std::string& text, const std::string& needle) {
    return text.find(needle) != std::string::npos;
}
std::pair<int, std::string> check(const Files& f, const std::string& pre, const std::string& circuit,
                                  const std::string& post, const std::string& extra = "") {
    return f.run("aqhl " + quote(f.write("pre.hsl", pre)) + " " + quote(f.write("circuit.qasm", circuit)) +
                 " " + quote(f.write("post.hsl", post)) + extra);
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
    BOOST_CHECK(contains(tree.second, "after x q[0]"));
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
    BOOST_CHECK(contains(r.second, "--no-prune"));
}
// benchmarks/all/control_mini/if-else: h; cx; measure; if (!o) x. Hand check: the
// two branches give span{|10>,|11>}, which is the postcondition.
BOOST_AUTO_TEST_CASE(control_mini_if_else_benchmark) {
    Files f;
    auto r = f.run("aqhl " + bench_args("if-else") + " --proof-tree");
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "R.IF-a"));
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
// Every predicate says where it comes from, and the join of the two branch
// postconditions (generators c|10>, c|11>, -c|10>, -c|11>) has rank 2, so the
// pruned run reports it while --no-prune does not.
BOOST_AUTO_TEST_CASE(provenance_and_pruning) {
    Files f;
    auto pruned = f.run("aqhl " + bench_args("if-else") + " --proof-tree");
    BOOST_CHECK_MESSAGE(pruned.first == 0, pruned.second);
    BOOST_CHECK(contains(pruned.second, "projected onto q[0]"));
    BOOST_CHECK(contains(pruned.second, "precondition of R.IF-a"));
    BOOST_CHECK(contains(pruned.second, "common postcondition of both branches"));
    BOOST_CHECK(contains(pruned.second, "pruned"));
    auto kept = f.run("aqhl " + bench_args("if-else") + " --proof-tree --no-prune");
    BOOST_CHECK_MESSAGE(kept.first == 0, kept.second);
    BOOST_CHECK(!contains(kept.second, "pruned"));
    BOOST_CHECK(contains(kept.second, "Result: VALID"));
}
// benchmarks/all/control_mini/while: the invariant is the entry space itself.
BOOST_AUTO_TEST_CASE(control_mini_while_benchmark) {
    Files f;
    auto r = f.run("aqhl " + bench_args("while") + " --proof-tree");
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "R.LP-a"));
    BOOST_CHECK(contains(r.second, "invariant"));
    BOOST_CHECK(contains(r.second, "least fixpoint"));
    BOOST_CHECK(contains(r.second, "R.LP-a precondition"));
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
// Exiting the loop leaves span{|10>,|11>}, which is not inside span{|10>}.
BOOST_AUTO_TEST_CASE(control_mini_while_wrong_post) {
    Files f;
    const auto wrong = f.write("post_wrong.hsl", kOneQubitZero.substr(0, 0) + "Extended Dirac\n{|10>}\n");
    const auto args = quote(bench("while", "pre.hsl")) + " " + quote(bench("while", "circuit.qasm")) +
                      " " + quote(wrong);
    auto r = f.run("aqhl " + args);
    BOOST_CHECK_MESSAGE(r.first == 2, r.second);
    BOOST_CHECK(contains(r.second, "Result: INVALID"));
}
// aqhl computes loop invariants itself, so a while line needs no "// file.hsl"
// comment, and a comment naming a file that does not exist is ignored. The
// circuit is the control_mini/while one with those comments changed; the wrong
// postcondition must still be rejected.
BOOST_AUTO_TEST_CASE(while_needs_no_invariant_comment) {
    Files f;
    const auto pre = quote(bench("while", "pre.hsl"));
    const auto post = quote(bench("while", "post.hsl"));
    const auto wrong = f.write("post_wrong.hsl", "Extended Dirac\n{|10>}\n");
    int index = 0;
    for (const auto* text : {&kWhileNoComment, &kWhileMissingInvariant}) {
        const auto circuit = f.write("while" + std::to_string(index++) + ".qasm", *text);
        auto ok = f.run("aqhl " + pre + " " + quote(circuit) + " " + post + " --proof-tree");
        BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
        BOOST_CHECK(contains(ok.second, "R.LP-a"));
        BOOST_CHECK(contains(ok.second, "Result: VALID"));
        auto no = f.run("aqhl " + pre + " " + quote(circuit) + " " + quote(wrong));
        BOOST_CHECK_MESSAGE(no.first == 2, no.second);
        BOOST_CHECK(contains(no.second, "Result: INVALID"));
    }
}
// Both else layouts; the branches map |1> to |0> and |0> to |1>.
BOOST_AUTO_TEST_CASE(if_else_layouts) {
    Files f;
    const auto pre = f.write("pre.hsl", kOneQubitSet);
    const auto good = f.write("post.hsl", kOneQubitSet);
    const auto bad = f.write("post_wrong.hsl", kOneQubitZero);
    const auto own = f.write("own.qasm", kIfElseOwnLine);
    const auto same = f.write("same.qasm", kIfElseSameLine);
    for (const auto& circuit : {own, same}) {
        auto ok = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(good));
        BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
        BOOST_CHECK(contains(ok.second, "Result: VALID"));
        auto no = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(bad));
        BOOST_CHECK_MESSAGE(no.first == 2, no.second);
        BOOST_CHECK(contains(no.second, "Result: INVALID"));
    }
}
// for is rejected with an error, not silently mishandled.
BOOST_AUTO_TEST_CASE(for_is_rejected) {
    Files f;
    const auto pre = f.write("pre.hsl", kOneQubitSet);
    const auto post = f.write("post.hsl", kOneQubitSet);
    const auto circuit = f.write("for.qasm", kForLoop);
    auto r = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(post));
    BOOST_CHECK_MESSAGE(r.first == 1, r.second);
    BOOST_CHECK(contains(r.second, "does not support"));
}
// reset qb[0] on span{|0>,|1>}: (measure 0) gives |0>, (measure 1 then x) gives |0>.
BOOST_AUTO_TEST_CASE(reset_single_qubit) {
    Files f;
    const auto pre = f.write("pre.hsl", kOneQubitSet);
    const auto good = f.write("post.hsl", kOneQubitZero);
    const auto bad = f.write("post_wrong.hsl", kOneQubitOne);
    const auto circuit = f.write("reset.qasm", kResetOne);
    auto ok = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(good) + " --proof-tree");
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "Ax.In-a"));
    BOOST_CHECK(contains(ok.second, "(measure 0)"));
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(bad));
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// h; cx; reset qb[0] on span{|10>,|11>}: before the reset the space is
// span{|00>-|11>, |01>-|10>}; (measure 0) = span{|00>,|01>} and
// (measure 1 then x) = span{|01>,|00>}, so the result is span{|00>,|01>}.
BOOST_AUTO_TEST_CASE(reset_entangled_qubit) {
    Files f;
    const auto pre = f.write("pre.hsl", kTwoQubitTop);
    const auto good = f.write("post.hsl", kTwoQubitLow);
    const auto bad = f.write("post_wrong.hsl", kTwoQubitZero);
    const auto circuit = f.write("reset.qasm", kResetEntangled);
    auto ok = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(good));
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(bad));
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// reset qb; resets every qubit of the register: span{|10>,|11>} becomes span{|00>}.
BOOST_AUTO_TEST_CASE(reset_whole_register) {
    Files f;
    const auto pre = f.write("pre.hsl", kTwoQubitTop);
    const auto post = f.write("post.hsl", kTwoQubitZero);
    const auto circuit = f.write("reset.qasm", kResetRegister);
    auto r = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(post) + " --proof-tree");
    BOOST_CHECK_MESSAGE(r.first == 0, r.second);
    BOOST_CHECK(contains(r.second, "reset qb[0]"));
    BOOST_CHECK(contains(r.second, "reset qb[1]"));
    BOOST_CHECK(contains(r.second, "Result: VALID"));
}
// Hardware qubits ($0) are not supported and must be reported, not ignored.
BOOST_AUTO_TEST_CASE(reset_hardware_qubit_is_rejected) {
    Files f;
    const auto pre = f.write("pre.hsl", kOneQubitSet);
    const auto post = f.write("post.hsl", kOneQubitZero);
    const auto circuit = f.write("reset.qasm", kResetHardware);
    auto r = f.run("aqhl " + quote(pre) + " " + quote(circuit) + " " + quote(post));
    BOOST_CHECK_MESSAGE(r.first == 1, r.second);
    BOOST_CHECK(contains(r.second, "Unsupported reset operand"));
}
// qubit[1] p; qubit[1] q; flattens to p[0]=0, q[0]=1, so x q[0] turns |00> into |01>.
BOOST_AUTO_TEST_CASE(multi_register_gate_position) {
    Files f;
    auto ok = check(f, kTwoQubitZero, kRegsX, kTwoQubitZeroOne);
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = check(f, kTwoQubitZero, kRegsX, kTwoQubitOneZero);
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// Both operands of cx p[0], q[0] are rewritten; the proof tree keeps the original text.
BOOST_AUTO_TEST_CASE(multi_register_two_qubit_gate) {
    Files f;
    auto ok = check(f, kTwoQubitZero, kRegsCx, kTwoQubitOneOne, " --proof-tree");
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "cx p[0], q[0]"));
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = check(f, kTwoQubitZero, kRegsCx, kTwoQubitOneZero);
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// reset p; touches only register p: |11> becomes |01>.
BOOST_AUTO_TEST_CASE(multi_register_reset_one_register) {
    Files f;
    auto ok = check(f, kTwoQubitZero, kRegsResetP, kTwoQubitZeroOne, " --proof-tree");
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "reset p[0]"));
    BOOST_CHECK(!contains(ok.second, "reset q[0]"));
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = check(f, kTwoQubitZero, kRegsResetP, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// qubit[2] p; qubit[1] q; reset p; resets p[0], p[1] and keeps q: |111> becomes |001>.
BOOST_AUTO_TEST_CASE(multi_register_reset_wide_register) {
    Files f;
    auto ok = check(f, kThreeQubitZero, kRegsWideResetP, kThreeQubitLast, " --proof-tree");
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "reset p[0]"));
    BOOST_CHECK(contains(ok.second, "reset p[1]"));
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = check(f, kThreeQubitZero, kRegsWideResetP, kThreeQubitAll);
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// Measuring q[0] and flipping p[0] on outcome 1: span{|00>,|01>} becomes span{|00>,|11>}.
BOOST_AUTO_TEST_CASE(multi_register_measure_and_if) {
    Files f;
    auto ok = check(f, kTwoQubitLow, kRegsMeasure, kTwoQubitBell);
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = check(f, kTwoQubitLow, kRegsMeasure, kTwoQubitBellWrong);
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// Bad register uses are errors (exit code 1), never silently mapped by digits.
BOOST_AUTO_TEST_CASE(multi_register_errors) {
    Files f;
    auto unknown = check(f, kTwoQubitZero, kRegsUnknown, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(unknown.first == 1, unknown.second);
    BOOST_CHECK(contains(unknown.second, "Unknown quantum register"));
    auto range = check(f, kTwoQubitZero, kRegsRange, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(range.first == 1, range.second);
    BOOST_CHECK(contains(range.second, "out of range"));
    auto few = check(f, kTwoQubitZero, kRegsTooFew, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(few.first == 1, few.second);
    BOOST_CHECK(contains(few.second, "differs from the precondition"));
    auto twice = check(f, kTwoQubitZero, kRegsTwice, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(twice.first == 1, twice.second);
    BOOST_CHECK(contains(twice.second, "declared twice"));
}
// RY(pi/3)^3 = RY(pi): three cry(pi/3) turn |10> into |11>. The intermediate
// amplitudes contain sqrt(3), the final one does not. Two applications do not.
BOOST_AUTO_TEST_CASE(cry_pi_over_3_three_times) {
    Files f;
    auto ok = check(f, kTwoQubitZero, kCryThird, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto wrong = check(f, kTwoQubitZero, kCryThird, kTwoQubitOneZero);
    BOOST_CHECK_MESSAGE(wrong.first == 2, wrong.second);
    BOOST_CHECK(contains(wrong.second, "Result: INVALID"));
    auto twice = check(f, kTwoQubitZero, kCryTwice, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(twice.first == 2, twice.second);
    BOOST_CHECK(contains(twice.second, "Result: INVALID"));
}
// RY(pi) |0> = |1>, so cry(pi) acts like cx on |10>.
BOOST_AUTO_TEST_CASE(cry_pi) {
    Files f;
    auto ok = check(f, kTwoQubitZero, kCryPi, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(ok.first == 0, ok.second);
    BOOST_CHECK(contains(ok.second, "Result: VALID"));
    auto no = check(f, kTwoQubitZero, kCryPi, kTwoQubitOneZero);
    BOOST_CHECK_MESSAGE(no.first == 2, no.second);
    BOOST_CHECK(contains(no.second, "Result: INVALID"));
}
// ctrl @ x is cx; ctrl @ rx(pi) = -i X on the target, which spans the same state.
BOOST_AUTO_TEST_CASE(ctrl_modifier_gates) {
    Files f;
    auto cx = check(f, kTwoQubitZero, kCtrlX, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(cx.first == 0, cx.second);
    BOOST_CHECK(contains(cx.second, "Result: VALID"));
    auto rx = check(f, kTwoQubitZero, kCtrlRxPi, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(rx.first == 0, rx.second);
    BOOST_CHECK(contains(rx.second, "Result: VALID"));
    auto bad = check(f, kTwoQubitZero, kCtrlX, kTwoQubitOneZero);
    BOOST_CHECK_MESSAGE(bad.first == 2, bad.second);
    BOOST_CHECK(contains(bad.second, "Result: INVALID"));
}
// crx must not be read as rx on the target: with the control at |0> nothing happens.
// With the control at |1>, crx(pi/2) gives (|10> - i|11>)/sqrt2.
BOOST_AUTO_TEST_CASE(crx_is_controlled) {
    Files f;
    auto idle = check(f, kTwoQubitZero, kCrxIdle, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(idle.first == 0, idle.second);
    BOOST_CHECK(contains(idle.second, "Result: VALID"));
    auto active = check(f, kTwoQubitZero, kCrxActive, kTwoQubitTop);
    BOOST_CHECK_MESSAGE(active.first == 0, active.second);
    BOOST_CHECK(contains(active.second, "Result: VALID"));
    auto only_one = check(f, kTwoQubitZero, kCrxActive, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(only_one.first == 2, only_one.second);
    BOOST_CHECK(contains(only_one.second, "Result: INVALID"));
    auto only_zero = check(f, kTwoQubitZero, kCrxActive, kTwoQubitOneZero);
    BOOST_CHECK_MESSAGE(only_zero.first == 2, only_zero.second);
    BOOST_CHECK(contains(only_zero.second, "Result: INVALID"));
}
// cp(pi) is cz: h; cz; h on the target flips it, so |10> becomes |11>. cp(pi/2) does not.
BOOST_AUTO_TEST_CASE(cp_phase) {
    Files f;
    auto full = check(f, kTwoQubitZero, kCpPi, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(full.first == 0, full.second);
    BOOST_CHECK(contains(full.second, "Result: VALID"));
    auto half = check(f, kTwoQubitZero, kCpHalfPi, kTwoQubitOneOne);
    BOOST_CHECK_MESSAGE(half.first == 2, half.second);
    BOOST_CHECK(contains(half.second, "Result: INVALID"));
}
// p(pi) = z and p(pi/4)^4 = z: h; z; h maps |0> to |1>.
BOOST_AUTO_TEST_CASE(single_qubit_phase) {
    Files f;
    auto pi_gate = check(f, kOneQubitZero, kPhasePi, kOneQubitOne);
    BOOST_CHECK_MESSAGE(pi_gate.first == 0, pi_gate.second);
    BOOST_CHECK(contains(pi_gate.second, "Result: VALID"));
    auto quarter = check(f, kOneQubitZero, kPhaseQuarterFour, kOneQubitOne);
    BOOST_CHECK_MESSAGE(quarter.first == 0, quarter.second);
    BOOST_CHECK(contains(quarter.second, "Result: VALID"));
    auto wrong = check(f, kOneQubitZero, kPhasePi, kOneQubitZero);
    BOOST_CHECK_MESSAGE(wrong.first == 2, wrong.second);
    BOOST_CHECK(contains(wrong.second, "Result: INVALID"));
}
// Unsupported angles, several controls, unknown ctrl @ gates and wrong operand counts are errors.
BOOST_AUTO_TEST_CASE(extended_gate_errors) {
    Files f;
    auto angle = check(f, kTwoQubitZero, kBadAngle, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(angle.first == 1, angle.second);
    BOOST_CHECK(contains(angle.second, "not supported"));
    auto multi = check(f, kTwoQubitZero, kBadMultiControl, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(multi.first == 1, multi.second);
    BOOST_CHECK(contains(multi.second, "Only a single control"));
    auto gate = check(f, kTwoQubitZero, kBadCtrlGate, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(gate.first == 1, gate.second);
    BOOST_CHECK(contains(gate.second, "not supported"));
    auto operands = check(f, kTwoQubitZero, kBadOperands, kTwoQubitZero);
    BOOST_CHECK_MESSAGE(operands.first == 1, operands.second);
    BOOST_CHECK(contains(operands.second, "expects 2 qubit operand"));
}
