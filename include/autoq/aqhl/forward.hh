#ifndef AUTOQ_AQHL_FORWARD_HH
#define AUTOQ_AQHL_FORWARD_HH

#include <cstddef>
#include <string>
#include <utility>
#include <vector>
#include "autoq/aqhl/ast.hh"
#include "autoq/aqhl/proof_tree.hh"
#include "autoq/aut_description.hh"
#include "autoq/span/inclusion.hh"
#include "autoq/util/qasm_regex.hh"

// Forward proof construction. Predicates are generating sets (automata) read as
// the subspaces they span; measure() projects (without normalizing, which is
// irrelevant for spans) and operator|| is the join. No meet is ever needed:
//   if:    {pre} -R.Or-> {M_t pre v M_e pre}; R.IF-a over the branches.
//   while: R is the least subspace with pre in R and S(M_c R) in R (ascending
//          chain, so the iteration terminates). With P = M_c R, E = M_e R and
//          L = E v P, the premise {P} S {L} holds because S(P) in R in L, and
//          R.LP-a gives {L} while {E}; R.Or links pre to L.
// Partial correctness only; no ranking function is computed.
namespace AUTOQ::AQHL {
struct Config {
    AUTOQ::Span::Limits limits{};
    std::size_t max_iterations = 64;
};

struct LoopResult {
    Aut invariant;
    AUTOQ::Span::Result status;
};

class Prover {
public:
    Prover(ProofTree& tree, const AUTOQ::QasmRegexes& re, const std::vector<int>& perm,
           int qubits, const Config& config)
        : tree_(tree), re_(re), perm_(perm), qubits_(qubits), config_(config) {}

    Obligation include(std::size_t from, std::size_t to) const {
        AUTOQ::Span::Options options;
        options.qubits = qubits_;
        options.limits = config_.limits;
        Obligation o;
        o.text = tree_.names.at(from) + " ⊆span " + tree_.names.at(to);
        o.result = AUTOQ::Span::check_inclusion(tree_.predicates.at(from), tree_.predicates.at(to), options);
        return o;
    }

    Node prove_block(const Block& block, std::size_t pre) {
        if (block.empty()) return leaf("Ax.Sk", "skip", pre, pre);
        Node acc = prove_stmt(block.front(), pre);
        for (std::size_t k = 1; k < block.size(); ++k) {
            Node next = prove_stmt(block[k], acc.post);
            acc = sequence(std::move(acc), std::move(next));
        }
        return acc;
    }

private:
    ProofTree& tree_;
    const AUTOQ::QasmRegexes& re_;
    const std::vector<int>& perm_;
    int qubits_;
    Config config_;

    // Strongest postcondition without building proof nodes (used by the fixpoint).
    Aut image(const Block& block, Aut a) const {
        for (const Stmt& s : block) {
            switch (s.kind) {
                case StmtKind::Gate:
                    a.single_gate_execute(s.text, re_, perm_);
                    break;
                case StmtKind::If: {
                    const bool then_outcome = !s.negate;
                    Aut t = image(s.then_block, a.measure(s.qubit, then_outcome));
                    Aut e = image(s.else_block, a.measure(s.qubit, !then_outcome));
                    a = t || e;
                    break;
                }
                case StmtKind::While: {
                    const LoopResult lr = fixpoint(s, a);
                    a = lr.invariant.measure(s.qubit, s.negate);
                    break;
                }
            }
        }
        return a;
    }

    LoopResult fixpoint(const Stmt& s, const Aut& entry) const {
        AUTOQ::Span::Options options;
        options.qubits = qubits_;
        options.limits = config_.limits;
        const bool continue_outcome = !s.negate;
        Aut r = entry;
        for (std::size_t k = 0; k < config_.max_iterations; ++k) {
            Aut next = image(s.body, r.measure(s.qubit, continue_outcome));
            AUTOQ::Span::Result res = AUTOQ::Span::check_inclusion(next, r, options);
            if (res.outcome != AUTOQ::Span::Outcome::NotIncluded) return LoopResult{r, res};
            r = r || next;
        }
        AUTOQ::Span::Result limit;
        limit.outcome = AUTOQ::Span::Outcome::ResourceLimit;
        limit.message = "loop fixpoint iteration limit reached";
        return LoopResult{r, limit};
    }

    Node weaken_post(Node body, std::size_t post) {
        const std::size_t pre = body.pre;
        std::vector<Obligation> obligations;
        obligations.push_back(include(body.post, post));
        return order(std::move(body), pre, post, std::move(obligations));
    }

    Node prove_stmt(const Stmt& s, std::size_t pre) {
        switch (s.kind) {
            case StmtKind::Gate: return prove_gate(s, pre);
            case StmtKind::If: return prove_if(s, pre);
            case StmtKind::While: return prove_while(s, pre);
        }
        return leaf("Ax.Sk", "skip", pre, pre);
    }

    Node prove_gate(const Stmt& s, std::size_t pre) {
        Aut a = tree_.predicates.at(pre);
        a.single_gate_execute(s.text, re_, perm_);
        const std::size_t post = tree_.add_fresh(a);
        return leaf("Ax.UT", s.display, pre, post);
    }

    Node prove_if(const Stmt& s, std::size_t pre) {
        const Aut a = tree_.predicates.at(pre);
        const bool then_outcome = !s.negate;
        const std::size_t p_then = tree_.add_fresh(a.measure(s.qubit, then_outcome));
        const std::size_t p_else = tree_.add_fresh(a.measure(s.qubit, !then_outcome));
        const std::size_t w = tree_.add_fresh(tree_.predicates.at(p_then) || tree_.predicates.at(p_else));
        Node n_then = prove_block(s.then_block, p_then);
        Node n_else = prove_block(s.else_block, p_else);
        const std::size_t q = tree_.add_fresh(tree_.predicates.at(n_then.post) || tree_.predicates.at(n_else.post));
        Node node;
        node.rule = "R.IF-a";
        node.program = s.display;
        node.pre = w;
        node.post = q;
        node.premises.push_back(weaken_post(std::move(n_then), q));
        node.premises.push_back(weaken_post(std::move(n_else), q));
        std::vector<Obligation> obligations;
        obligations.push_back(include(pre, w));
        return order(std::move(node), pre, q, std::move(obligations));
    }

    Node prove_while(const Stmt& s, std::size_t pre) {
        const Aut entry = tree_.predicates.at(pre);
        const LoopResult fixed = fixpoint(s, entry);
        const bool continue_outcome = !s.negate;
        const std::size_t inv = tree_.add_fresh(fixed.invariant);
        const std::size_t body_pre = tree_.add_fresh(fixed.invariant.measure(s.qubit, continue_outcome));
        const std::size_t exit_pre = tree_.add_fresh(fixed.invariant.measure(s.qubit, s.negate));
        const std::size_t loop_pre = tree_.add_fresh(tree_.predicates.at(exit_pre) || tree_.predicates.at(body_pre));
        Node body = weaken_post(prove_block(s.body, body_pre), loop_pre);
        Node loop;
        loop.rule = "R.LP-a";
        loop.program = s.display;
        loop.note = "invariant " + tree_.names.at(inv);
        loop.pre = loop_pre;
        loop.post = exit_pre;
        Obligation fix;
        fix.text = "fixpoint: body image of " + tree_.names.at(body_pre) + " ⊆span " + tree_.names.at(inv);
        fix.result = fixed.status;
        loop.obligations.push_back(std::move(fix));
        loop.premises.push_back(std::move(body));
        std::vector<Obligation> obligations;
        obligations.push_back(include(pre, loop_pre));
        return order(std::move(loop), pre, exit_pre, std::move(obligations));
    }
};
} // namespace AUTOQ::AQHL
#endif
