#ifndef AUTOQ_AQHL_PROOF_TREE_HH
#define AUTOQ_AQHL_PROOF_TREE_HH

#include <cstddef>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#include "autoq/aut_description.hh"
#include "autoq/span/inclusion.hh"

// Forward proof trees over concrete or symbolic automata. Rule names follow Zhou,
// Yu and Ying, An Applied Quantum Hoare Logic (PLDI 2019): Ax.Sk, Ax.UT, R.SC,
// R.IF-a, R.LP-a and R.Or. R.Or is the Loewner-order rule; for projections it is
// subspace inclusion, which is checked here with span inclusion.
namespace AUTOQ::AQHL {
using Aut = AUTOQ::ConcreteAutomata;

struct Obligation {
    std::string text{};
    AUTOQ::Span::Result result{};
    std::string reason{};  // why it holds, if span inclusion was not run for it
};

struct Node {
    std::string rule{};
    std::string program{};
    std::string note{};
    std::size_t pre = 0;
    std::size_t post = 0;
    std::vector<Node> premises;
    std::vector<Obligation> obligations;
};

template<class A = Aut>
struct ProofTree {
    std::vector<A> predicates;
    std::vector<std::string> names;
    std::vector<std::string> origins;  // where each predicate comes from
    Node root;
    std::size_t counter = 0;
    std::size_t add(const A& aut, const std::string& name, const std::string& origin = "") {
        predicates.push_back(aut);
        names.push_back(name);
        origins.push_back(origin);
        return predicates.size() - 1;
    }
    std::size_t add_fresh(const A& aut, const std::string& origin = "") {
        return add(aut, "A" + std::to_string(counter++), origin);
    }
};

enum class Verdict { Valid, Invalid, Inconclusive, Unsupported };

inline Node leaf(const std::string& rule, const std::string& program,
                 std::size_t pre, std::size_t post) {
    Node n;
    n.rule = rule;
    n.program = program;
    n.pre = pre;
    n.post = post;
    return n;
}

// Left-associative sequencing: ((s1; s2); s3); ...
inline Node sequence(Node left, Node right) {
    Node n;
    n.rule = "R.SC";
    n.program = left.program + "; " + right.program;
    n.pre = left.pre;
    n.post = right.post;
    n.premises.push_back(std::move(left));
    n.premises.push_back(std::move(right));
    return n;
}

// R.Or: strengthen the precondition and/or weaken the postcondition of body.
inline Node order(Node body, std::size_t pre, std::size_t post,
                  std::vector<Obligation> obligations) {
    Node n;
    n.rule = "R.Or";
    n.program = body.program;
    n.pre = pre;
    n.post = post;
    n.obligations = std::move(obligations);
    n.premises.push_back(std::move(body));
    return n;
}

namespace detail {
inline void scan(const Node& n, bool& invalid, bool& limit, bool& unsupported) {
    for (const auto& ob : n.obligations) {
        switch (ob.result.outcome) {
            case AUTOQ::Span::Outcome::Included: break;
            case AUTOQ::Span::Outcome::NotIncluded: invalid = true; break;
            case AUTOQ::Span::Outcome::ResourceLimit: limit = true; break;
            case AUTOQ::Span::Outcome::UnsupportedInput: unsupported = true; break;
        }
    }
    for (const auto& child : n.premises) scan(child, invalid, limit, unsupported);
}

inline std::string abbreviate(const std::string& s, std::size_t max_size) {
    if (s.size() <= max_size) return s;
    return s.substr(0, max_size - 3) + "...";
}

inline const char* mark(AUTOQ::Span::Outcome outcome) {
    switch (outcome) {
        case AUTOQ::Span::Outcome::Included: return "✓";
        case AUTOQ::Span::Outcome::NotIncluded: return "✗";
        default: return "?";
    }
}

template<class A>
inline std::string label(const ProofTree<A>& t, const Node& n) {
    std::ostringstream o;
    o << n.rule << "  {" << t.names.at(n.pre) << "} " << abbreviate(n.program, 64)
      << " {" << t.names.at(n.post) << "}";
    if (!n.note.empty()) o << "  (" << n.note << ")";
    for (const auto& ob : n.obligations)
        o << "  [" << ob.text << ": " << AUTOQ::Span::to_string(ob.result.outcome)
          << (ob.reason.empty() ? std::string() : " " + ob.reason)
          << " " << mark(ob.result.outcome) << "]";
    return o.str();
}

template<class A>
inline void print_node(std::ostream& os, const ProofTree<A>& t, const Node& n,
                       const std::string& prefix, bool is_root, bool is_last) {
    os << prefix << (is_root ? "" : (is_last ? "└─ " : "├─ ")) << label(t, n) << std::endl;
    const std::string child_prefix = prefix + (is_root ? "" : (is_last ? "   " : "│  "));
    for (std::size_t i = 0; i < n.premises.size(); ++i)
        print_node(os, t, n.premises[i], child_prefix, false, i + 1 == n.premises.size());
}

// Reuses Automata::print_language by capturing std::cout, so the output format
// is exactly the one used elsewhere in AutoQ: one generator per tree, written
// as a sum of (amplitude)|basis> terms with nonzero amplitude.
template<class A>
inline std::vector<std::string> generators(const A& aut) {
    A copy = aut;
    copy.fraction_simplification();
    std::ostringstream buffer;
    std::streambuf* old = std::cout.rdbuf(buffer.rdbuf());
    try {
        copy.print_language();
    } catch (...) {
        std::cout.rdbuf(old);
        throw;
    }
    std::cout.rdbuf(old);
    const std::string text = buffer.str();
    std::vector<std::string> result;
    const auto open = text.find('{');
    const auto close = text.rfind('}');
    if (open == std::string::npos || close == std::string::npos || close <= open + 1)
        return result;
    const std::string inner = text.substr(open + 1, close - open - 1);
    std::string separator = ",";
    separator += static_cast<char>(10);
    separator += ' ';
    std::size_t start = 0;
    while (true) {
        const auto pos = inner.find(separator, start);
        if (pos == std::string::npos) {
            result.push_back(inner.substr(start));
            break;
        }
        result.push_back(inner.substr(start, pos - start));
        start = pos + separator.size();
    }
    return result;
}

template<class A>
inline void print_predicates(std::ostream& os, const ProofTree<A>& t, std::size_t max_generators) {
    for (std::size_t i = 0; i < t.predicates.size(); ++i) {
        const std::string note = t.origins[i].empty() ? std::string() : "   -- " + t.origins[i];
        const auto gens = generators(t.predicates[i]);
        if (gens.empty()) {
            os << t.names[i] << " = {}" << note << std::endl;
            continue;
        }
        os << t.names[i] << " = {" << note << std::endl;
        const std::size_t shown =
            (max_generators == 0 || gens.size() <= max_generators) ? gens.size() : max_generators;
        for (std::size_t j = 0; j < shown; ++j)
            os << "  " << (gens[j].empty() ? std::string("0") : gens[j])
               << (j + 1 < gens.size() ? "," : "") << std::endl;
        if (shown < gens.size())
            os << "  ... (+" << (gens.size() - shown) << " more)" << std::endl;
        os << "}" << std::endl;
    }
}
} // namespace detail

template<class A>
inline Verdict verdict(const ProofTree<A>& t) {
    bool invalid = false, limit = false, unsupported = false;
    detail::scan(t.root, invalid, limit, unsupported);
    if (invalid) return Verdict::Invalid;
    if (unsupported) return Verdict::Unsupported;
    if (limit) return Verdict::Inconclusive;
    return Verdict::Valid;
}

inline const char* verdict_name(Verdict v) {
    switch (v) {
        case Verdict::Valid: return "VALID";
        case Verdict::Invalid: return "INVALID";
        case Verdict::Inconclusive: return "INCONCLUSIVE";
        case Verdict::Unsupported: return "UNSUPPORTED";
    }
    return "UNSUPPORTED";
}

// Same exit codes as span-inclusion.
inline int exit_code(Verdict v) {
    switch (v) {
        case Verdict::Valid: return 0;
        case Verdict::Invalid: return 2;
        case Verdict::Inconclusive: return 3;
        case Verdict::Unsupported: return 4;
    }
    return 4;
}

inline void print_failures(std::ostream& os, const Node& n) {
    for (const auto& ob : n.obligations) {
        if (ob.result.outcome == AUTOQ::Span::Outcome::Included) continue;
        const auto& r = ob.result;
        os << "Obligation not discharged (" << n.rule << ", " << ob.text
           << "): " << AUTOQ::Span::to_string(r.outcome);
        if (!r.message.empty()) os << " - " << r.message;
        os << std::endl;
        if (r.witness) {
            os << "  witness (a run of the source automaton that is not in the span of the target):" << std::endl;
            const auto& gamma = r.witness->gamma;
            for (std::size_t d = 0; d < gamma.size(); ++d) {
                for (const auto& [state, tr] : gamma[d]) {
                    os << "    layer " << d << ": state " << state << " -> " << tr.label;
                    if (!tr.children.empty()) {
                        os << " children [";
                        for (std::size_t k = 0; k < tr.children.size(); ++k)
                            os << (k ? ", " : "") << tr.children[k];
                        os << "]";
                    }
                    os << std::endl;
                }
            }
        }
    }
    for (const auto& child : n.premises) print_failures(os, child);
}

template<class A>
inline void print(std::ostream& os, const ProofTree<A>& t, std::size_t max_generators) {
    os << "Proof tree (aQHL, forward):" << std::endl;
    detail::print_node(os, t, t.root, "", true, true);
    os << std::endl << "Predicates (generating sets; each generator lists its nonzero coordinates):" << std::endl;
    detail::print_predicates(os, t, max_generators);
    print_failures(os, t.root);
}
} // namespace AUTOQ::AQHL
#endif
