#ifndef AUTOQ_SPAN_PRUNE_HH
#define AUTOQ_SPAN_PRUNE_HH

#include <cstddef>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#include "autoq/span/inclusion.hh"

// Exact removal of linearly dependent generators from a concrete automaton.
// The runs of the automaton are the generators; a run is dropped when it lies in
// the span of the runs kept before it (same exact test as inclusion.hh, no
// floating point). The span is unchanged. The result is the disjoint union of
// the kept runs, so sharing between runs is lost. If nothing can be removed, the
// input is returned unchanged; on a resource limit or unsupported input the
// input is also returned unchanged and message says why.
namespace AUTOQ::Span {
struct PruneResult {
    Aut automaton;
    bool pruned = false;
    std::size_t before = 0;
    std::size_t after = 0;
    std::string message;
};

namespace detail {
inline Aut rebuild(const Aut& original, const std::vector<CompressedRun>& runs) {
    Aut out;
    out.name = original.name;
    out.qubitNum = original.qubitNum;
    out.vars = original.vars;
    out.constraints = original.constraints;
    State next = 0;
    for (const CompressedRun& run : runs) {
        std::vector<std::map<State, State>> fresh(run.gamma.size());
        for (std::size_t d = 0; d < run.gamma.size(); ++d)
            for (const auto& entry : run.gamma[d]) fresh[d][entry.first] = next++;
        out.finalStates.push_back(fresh.front().at(run.root()));
        for (std::size_t d = 0; d < run.gamma.size(); ++d) {
            for (const auto& entry : run.gamma[d]) {
                Aut::StateVector children;
                if (d + 1 < run.gamma.size())
                    for (State child : entry.second.children)
                        children.push_back(fresh[d + 1].at(child));
                out.transitions[entry.second.label][fresh[d].at(entry.first)].insert(children);
            }
        }
    }
    out.stateNum = next;
    return out;
}
} // namespace detail

inline PruneResult prune(const Aut& a, const Options& options) {
    PruneResult result;
    result.automaton = a;
    if (!detail::exact_backend()) {
        result.message = "Pruning requires FiveTuple, nTuple with N=4, or RadicalTuple";
        return result;
    }
    if (options.qubits < 0) {
        result.message = "Negative qubit depth";
        return result;
    }
    try {
        const auto index = detail::index_automaton(a);
        std::vector<CompressedRun> kept, batch;
        Stats stats;
        std::size_t run_count = 0;
        std::size_t total = 0;
        detail::enumerate(a, index, options.qubits, options.limits, stats, run_count,
            [&](const CompressedRun& run) {
                ++total;
                batch.push_back(run);
                if (batch.size() >= detail::batch_size(kept.size()))
                    detail::extend_basis(kept, batch, options.limits, stats);
                return true;
            });
        detail::extend_basis(kept, batch, options.limits, stats);
        result.before = total;
        result.after = kept.size();
        if (kept.empty() || kept.size() == total) return result;
        result.automaton = detail::rebuild(a, kept);
        result.pruned = true;
    } catch (const detail::BudgetExceeded&) {
        result.automaton = a;
        result.pruned = false;
        result.message = "Pruning stopped by a resource limit";
    } catch (const std::invalid_argument& e) {
        result.automaton = a;
        result.pruned = false;
        result.message = e.what();
    }
    return result;
}
} // namespace AUTOQ::Span
#endif
