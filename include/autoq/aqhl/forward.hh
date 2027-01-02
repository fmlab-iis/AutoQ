#ifndef AUTOQ_AQHL_FORWARD_HH
#define AUTOQ_AQHL_FORWARD_HH

#include <chrono>
#include <cstddef>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>
#include "autoq/aqhl/ast.hh"
#include "autoq/aqhl/proof_tree.hh"
#include "autoq/aut_description.hh"
#include "autoq/span/inclusion.hh"
#include "autoq/span/prune.hh"
#include "autoq/span/symbolic.hh"
#include "autoq/util/qasm_regex.hh"

// Forward proof construction. Predicates are generating sets (automata) read as
// the subspaces they span; measure() projects (without normalizing, which is
// irrelevant for spans) and operator|| is the join. No meet is ever needed:
//   if:    {pre} -R.Or-> {M_t pre v M_e pre}; R.IF-a over the branches.
//   while: R is the least subspace with pre in R and S(M_c R) in R. Every round
//          that does not stop adds at least one dimension, so the iteration
//          takes at most 2^n rounds for n qubits. With P = M_c R, E = M_e R
//          and L = E v P, the premise {P} S {L} holds because S(P) in R in L,
//          and R.LP-a gives {L} while {E}; R.Or links pre to L.
//   reset: Post = (measure 0 A) v x(measure 1 A). Ax.In-a has the precondition
//          I_q (x) ceil(Post), which equals Post v x(Post) because Post lies in
//          |0>_q (x) H; R.Or links pre to it.
// Partial correctness only; no ranking function is computed.
// Two ways to run it, with the same verdict: image() only pushes the predicate
// forward, prove_block() also builds the proof tree and keeps every predicate.
// Inclusions that hold by construction (a predicate in the join of its two
// measured components, a branch in the join of both branches, the loop body in
// an invariant whose fixpoint check succeeded) are recorded but not recomputed.
// What is checked: that every loop has reached its fixpoint, with span inclusion
// (concrete amplitudes only), and the final postcondition, see include_post().
// Linearly dependent generators are removed exactly (see span/prune.hh) after
// the measures and joins of resets and inside loops, where they would pile up,
// unless Config::prune is false. This lists all generators, so for an if outside
// every loop it is done only while building a proof tree, to keep it readable.
// The prover works over concrete automata and over symbolic automata (amplitude
// variables shared by name between pre and post, see span/symbolic.hh). With
// symbolic automata nothing is pruned, and a loop is not checked for a fixpoint:
// it runs 2^n rounds, after which the invariant is complete for every valuation
// of the variables because the span cannot grow more often, see fixpoint().
namespace AUTOQ::AQHL {
struct Config {
    AUTOQ::Span::Limits limits{};
    bool prune = true;
    bool post_set_check = true;  // try set inclusion before span inclusion for the postcondition
};

template<class A = Aut>
class Prover {
public:
    using Aut = A;
    static constexpr bool symbolic = std::is_same_v<A, AUTOQ::SymbolicAutomata>;

    Prover(ProofTree<A>& tree, const AUTOQ::QasmRegexes& re, const std::vector<int>& perm,
           int qubits, const Config& config)
        : tree_(tree), re_(re), perm_(perm), qubits_(qubits), config_(config) {}

    Obligation include(std::size_t from, std::size_t to) const {
        AUTOQ::Span::Options options;
        options.qubits = qubits_;
        options.limits = config_.limits;
        Obligation o;
        o.text = tree_.names.at(from) + " ⊆span " + tree_.names.at(to);
        o.result = check_inclusion(tree_.predicates.at(from), tree_.predicates.at(to), options);
        return o;
    }

    // The final check against the postcondition. If every state of a is a
    // multiple of a state of b (set inclusion), then a is in the span of b, and
    // no generator has to be listed. Otherwise only span inclusion can decide.
    Obligation include_post(std::size_t from, std::size_t to) const {
        if constexpr (!symbolic) {
            if (config_.post_set_check) {
                const auto start = std::chrono::steady_clock::now();
                const bool inside = tree_.predicates.at(from) <<= tree_.predicates.at(to);
                inclusion_time_ += std::chrono::steady_clock::now() - start;
                if (inside) {
                    Obligation o = by_construction(from, to);
                    o.reason = "set inclusion";
                    return o;
                }
            }
        }
        return include(from, to);
    }

    // Accumulated time of all span inclusion checks so far: proof obligations
    // and the convergence checks of loop fixpoints. Pruning is not included.
    std::chrono::steady_clock::duration inclusion_time() const { return inclusion_time_; }

    // Strongest postcondition without a proof tree. Loops whose fixpoint was not
    // reached are appended to open; the result is then only a lower bound.
    Aut image(const Block& block, Aut a, std::vector<Obligation>& open, bool in_loop = false) const {
        for (const Stmt& s : block) {
            switch (s.kind) {
                case StmtKind::Gate:
                    a.single_gate_execute(s.text, re_, perm_);
                    break;
                case StmtKind::Reset: {
                    Aut zero_part = project(a, s.qubit, false);
                    Aut one_part = project(a, s.qubit, true);
                    one_part.X(s.qubit);
                    a = tidy(zero_part || one_part);
                    break;
                }
                case StmtKind::If: {
                    const bool then_outcome = !s.negate;
                    const auto branch = [&](bool outcome) {
                        Aut part = a.measure(s.qubit, outcome);
                        return in_loop ? tidy(std::move(part)) : part;
                    };
                    Aut t = image(s.then_block, branch(then_outcome), open, in_loop);
                    Aut e = image(s.else_block, branch(!then_outcome), open, in_loop);
                    a = t || e;
                    if (in_loop) a = tidy(std::move(a));
                    break;
                }
                case StmtKind::While: {
                    const LoopResult lr = fixpoint(s, a);
                    if (lr.status.outcome != AUTOQ::Span::Outcome::Included) {
                        Obligation o;
                        o.text = "fixpoint of " + s.display;
                        o.result = lr.status;
                        open.push_back(std::move(o));
                    }
                    a = project(lr.invariant, s.qubit, s.negate);
                    break;
                }
            }
        }
        return a;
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
    struct LoopResult {
        Aut invariant;
        AUTOQ::Span::Result status;
        std::size_t iterations = 0;
    };

    ProofTree<A>& tree_;
    const AUTOQ::QasmRegexes& re_;
    const std::vector<int>& perm_;
    int qubits_;
    Config config_;
    mutable std::chrono::steady_clock::duration inclusion_time_{};

    // The only entry to the span inclusion procedures, so that all of them are timed.
    AUTOQ::Span::Result check_inclusion(const Aut& a, const Aut& b, const AUTOQ::Span::Options& options) const {
        const auto start = std::chrono::steady_clock::now();
        AUTOQ::Span::Result result;
        if constexpr (symbolic) result = AUTOQ::Span::Sym::check_inclusion(a, b, options);
        else result = AUTOQ::Span::check_inclusion(a, b, options);
        inclusion_time_ += std::chrono::steady_clock::now() - start;
        return result;
    }

    // Removes linearly dependent generators; appends a note when it did.
    // Symbolic automata are never pruned.
    Aut tidy(Aut a, std::string* note = nullptr) const {
        if constexpr (symbolic) {
            (void)note;
            return a;
        } else {
            if (!config_.prune) return a;
            AUTOQ::Span::Options options;
            options.qubits = qubits_;
            options.limits = config_.limits;
            AUTOQ::Span::PruneResult r = AUTOQ::Span::prune(a, options);
            if (!r.pruned) return a;
            if (note) *note += " [pruned " + std::to_string(r.before) + " -> " + std::to_string(r.after) + " generators]";
            return r.automaton;
        }
    }

    Aut project(const Aut& a, int qubit, bool outcome, std::string* note = nullptr) const {
        return tidy(a.measure(qubit, outcome), note);
    }

    LoopResult fixpoint(const Stmt& s, const Aut& entry) const {
        if constexpr (symbolic) {
            // For fixed values of the variables, let U_k be the span of the states
            // after at most k rounds. U_{k+1} depends only on U_k, so once the
            // dimension stays the same it stays the same forever, and it is at
            // most 2^n. Hence U_k with k = 2^n is the least fixpoint. Each round
            // runs the body on the states of the previous round only.
            LoopResult result{entry, AUTOQ::Span::Result{}, 0};
            if (qubits_ >= 63) {
                result.status.outcome = AUTOQ::Span::Outcome::ResourceLimit;
                result.status.message = "too many qubits for 2^n loop rounds with symbolic amplitudes";
                return result;
            }
            Aut latest = entry;
            const std::size_t rounds = std::size_t{1} << qubits_;
            for (; result.iterations < rounds; ++result.iterations) {
                std::vector<Obligation> open;
                latest = image(s.body, project(latest, s.qubit, !s.negate), open, true);
                if (!open.empty()) {
                    result.status = open.front().result;
                    return result;
                }
                result.invariant = result.invariant || latest;
            }
            result.status.outcome = AUTOQ::Span::Outcome::Included;
            return result;
        } else {
            AUTOQ::Span::Options options;
            options.qubits = qubits_;
            options.limits = config_.limits;
            const bool continue_outcome = !s.negate;
            Aut r = entry;
            for (std::size_t k = 0;; ++k) {
                std::vector<Obligation> open;
                Aut next = image(s.body, project(r, s.qubit, continue_outcome), open, true);
                if (!open.empty()) return LoopResult{r, open.front().result, k};
                AUTOQ::Span::Result res = check_inclusion(next, r, options);
                if (res.outcome != AUTOQ::Span::Outcome::NotIncluded) return LoopResult{r, res, k};
                r = tidy(r || next);
            }
        }
    }

    std::string projection_origin(std::size_t from, int qubit, bool outcome, const std::string& role) const {
        return tree_.names.at(from) + " projected onto q[" + std::to_string(qubit - 1) + "]=" +
               (outcome ? "1" : "0") + " (" + role + ")";
    }

    std::size_t add_projection(std::size_t from, int qubit, bool outcome, const std::string& role) {
        std::string origin = projection_origin(from, qubit, outcome, role);
        const Aut projected = project(tree_.predicates.at(from), qubit, outcome, &origin);
        return tree_.add_fresh(projected, origin);
    }

    std::size_t add_join(std::size_t x, std::size_t y, const std::string& role) {
        std::string origin = tree_.names.at(x) + " ∨ " + tree_.names.at(y) + " (" + role + ")";
        const Aut joined = tidy(tree_.predicates.at(x) || tree_.predicates.at(y), &origin);
        return tree_.add_fresh(joined, origin);
    }

    Obligation by_construction(std::size_t from, std::size_t to) const {
        Obligation o;
        o.text = tree_.names.at(from) + " ⊆span " + tree_.names.at(to);
        o.result.outcome = AUTOQ::Span::Outcome::Included;
        o.reason = "by construction";
        return o;
    }

    Node weaken_post(Node body, std::size_t post, Obligation obligation) {
        const std::size_t pre = body.pre;
        std::vector<Obligation> obligations;
        obligations.push_back(std::move(obligation));
        return order(std::move(body), pre, post, std::move(obligations));
    }

    Node prove_stmt(const Stmt& s, std::size_t pre) {
        switch (s.kind) {
            case StmtKind::Gate: return prove_gate(s, pre);
            case StmtKind::Reset: return prove_reset(s, pre);
            case StmtKind::If: return prove_if(s, pre);
            case StmtKind::While: return prove_while(s, pre);
        }
        return leaf("Ax.Sk", "skip", pre, pre);
    }

    Node prove_gate(const Stmt& s, std::size_t pre) {
        Aut a = tree_.predicates.at(pre);
        a.single_gate_execute(s.text, re_, perm_);
        const std::size_t post = tree_.add_fresh(a, tree_.names.at(pre) + " after " + s.display);
        return leaf("Ax.UT", s.display, pre, post);
    }

    // reset q: (measure 0) union (measure 1 followed by x), then Ax.In-a.
    Node prove_reset(const Stmt& s, std::size_t pre) {
        const std::string q = "q[" + std::to_string(s.qubit - 1) + "]";
        const std::size_t zero_part = add_projection(pre, s.qubit, false, s.display + ", component with " + q + "=0");
        const std::size_t one_part = add_projection(pre, s.qubit, true, s.display + ", component with " + q + "=1");
        Aut flipped = tree_.predicates.at(one_part);
        flipped.X(s.qubit);
        const std::size_t one_flipped = tree_.add_fresh(flipped,
            tree_.names.at(one_part) + " after x " + q + " (moves the " + q + "=1 component to " + q + "=0)");
        const std::size_t post = add_join(zero_part, one_flipped,
            "postcondition of " + s.display + ": (measure 0) ∪ (measure 1 then x)");
        Aut shifted = tree_.predicates.at(post);
        shifted.X(s.qubit);
        const std::size_t post_flipped = tree_.add_fresh(shifted, tree_.names.at(post) + " after x " + q);
        const std::size_t axiom_pre = add_join(post, post_flipped,
            "precondition of Ax.In-a: I_q ⊗ ⌈post⌉ = post ∨ x(post)");
        Node node = leaf("Ax.In-a", s.display, axiom_pre, post);
        std::vector<Obligation> obligations;
        obligations.push_back(by_construction(pre, axiom_pre));
        return order(std::move(node), pre, post, std::move(obligations));
    }

    Node prove_if(const Stmt& s, std::size_t pre) {
        const bool then_outcome = !s.negate;
        const std::size_t p_then = add_projection(pre, s.qubit, then_outcome, s.display + ", precondition of the then-branch");
        const std::size_t p_else = add_projection(pre, s.qubit, !then_outcome, s.display + ", precondition of the else-branch");
        const std::size_t w = add_join(p_then, p_else,
            "precondition of R.IF-a; " + tree_.names.at(pre) + " is inside it because every vector a = M0 a + M1 a");
        Node n_then = prove_block(s.then_block, p_then);
        Node n_else = prove_block(s.else_block, p_else);
        const std::size_t q = add_join(n_then.post, n_else.post, "common postcondition of both branches");
        Node node;
        node.rule = "R.IF-a";
        node.program = s.display;
        node.pre = w;
        node.post = q;
        const Obligation then_in = by_construction(n_then.post, q);
        const Obligation else_in = by_construction(n_else.post, q);
        node.premises.push_back(weaken_post(std::move(n_then), q, then_in));
        node.premises.push_back(weaken_post(std::move(n_else), q, else_in));
        std::vector<Obligation> obligations;
        obligations.push_back(by_construction(pre, w));
        return order(std::move(node), pre, q, std::move(obligations));
    }

    Node prove_while(const Stmt& s, std::size_t pre) {
        const Aut entry = tree_.predicates.at(pre);
        const LoopResult fixed = fixpoint(s, entry);
        const bool continue_outcome = !s.negate;
        const std::size_t inv = tree_.add_fresh(fixed.invariant,
            "loop invariant R = least fixpoint of R := R ∨ S(M_cont R) starting from " + tree_.names.at(pre) +
            " (" + std::to_string(fixed.iterations) + (symbolic ? " rounds)" : " growth steps)"));
        const std::size_t body_pre = add_projection(inv, s.qubit, continue_outcome,
            "continue branch: precondition P = M_cont R of the loop body");
        const std::size_t exit_pre = add_projection(inv, s.qubit, s.negate,
            "exit branch: postcondition E = M_exit R of the loop");
        const std::size_t loop_pre = add_join(exit_pre, body_pre,
            "R.LP-a precondition L = E ∨ P; it contains the invariant " + tree_.names.at(inv) + " and may be larger");
        // The body stays in the invariant because the fixpoint was reached. If it
        // was not, this premise is open for the same reason, not refuted.
        Node body_proof = prove_block(s.body, body_pre);
        Obligation stays = by_construction(body_proof.post, loop_pre);
        if (fixed.status.outcome != AUTOQ::Span::Outcome::Included) {
            stays.result = fixed.status;
            stays.reason.clear();
        }
        Node body = weaken_post(std::move(body_proof), loop_pre, std::move(stays));
        Node loop;
        loop.rule = "R.LP-a";
        loop.program = s.display;
        loop.note = "invariant " + tree_.names.at(inv);
        loop.pre = loop_pre;
        loop.post = exit_pre;
        Obligation fix;
        fix.text = "fixpoint: body image of " + tree_.names.at(body_pre) + " ⊆span " + tree_.names.at(inv);
        fix.result = fixed.status;
        if (symbolic && fixed.status.outcome == AUTOQ::Span::Outcome::Included)
            fix.reason = "by the dimension bound 2^n";
        loop.obligations.push_back(std::move(fix));
        loop.premises.push_back(std::move(body));
        std::vector<Obligation> obligations;
        obligations.push_back(by_construction(pre, loop_pre));
        return order(std::move(loop), pre, exit_pre, std::move(obligations));
    }
};
} // namespace AUTOQ::AQHL
#endif
