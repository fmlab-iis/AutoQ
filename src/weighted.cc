#include "autoq/weighted.hh"

#include <algorithm>
#include <array>
#include <bit>
#include <deque>
#include <functional>
#include <limits>
#include <numeric>
#include <optional>
#include <set>
#include <unordered_map>

namespace AUTOQ {
namespace {

using Integer = boost::multiprecision::cpp_int;
using Angle = boost::rational<Integer>;
using Tag = ConcreteAutomata::Tag;
using InputState = ConcreteAutomata::State;
using Id = std::uint32_t;

// Normalization can introduce odd denominators even when every amplitude
// before normalization is dyadic. Use the full field Q[z]/(z^4+1).
struct Weight {
    std::array<Integer, 4> coefficients{};
    Integer denominator{1};

    explicit Weight(int real = 0) : coefficients{real, 0, 0, 0} {}

    Weight(std::array<Integer, 4> values, Integer scale)
        : coefficients(std::move(values)), denominator(std::move(scale)) {
        if (denominator < 0) {
            denominator = -denominator;
            for (auto& value : coefficients)
                value = -value;
        }
        if (denominator == 1)
            return;
        Integer common = denominator;
        for (const auto& value : coefficients) {
            common = boost::integer::gcd(common, value);
            if (common == 1)
                return;
        }
        denominator /= common;
        for (auto& value : coefficients)
            value /= common;
    }

    static Weight from_amplitude(const Complex::FiveTuple& value) {
        const auto power = value[4].convert_to<long>();
        std::array<Integer, 4> terms{value[0], value[1], value[2], value[3]};
        if (power % 2 != 0) {
            // Multiply by sqrt(2) = z - z^3, then divide by one extra sqrt(2).
            terms = {value[1] - value[3], value[0] + value[2],
                     value[1] + value[3], value[2] - value[0]};
        }
        const auto shift = power / 2 + (power > 0 && power % 2 != 0 ? 1 : 0);
        if (shift >= 0)
            return Weight(std::move(terms), Integer(1) << shift);
        for (auto& term : terms)
            term <<= -shift;
        return Weight(std::move(terms), 1);
    }

    bool zero() const {
        return std::all_of(coefficients.begin(), coefficients.end(),
                           [](const Integer& value) { return value == 0; });
    }

    bool operator<(const Weight& other) const {
        return std::tie(denominator, coefficients) < std::tie(other.denominator, other.coefficients);
    }

    bool operator==(const Weight&) const = default;

    Weight operator+(const Weight& other) const {
        const auto common = boost::integer::gcd(denominator, other.denominator);
        const Integer left = other.denominator / common;
        const Integer right = denominator / common;
        std::array<Integer, 4> result;
        for (std::size_t i = 0; i < result.size(); ++i)
            result[i] = coefficients[i] * left + other.coefficients[i] * right;
        return Weight(std::move(result), denominator * left);
    }

    Weight operator*(const Weight& other) const {
        std::array<Integer, 4> result{};
        for (std::size_t i = 0; i < coefficients.size(); ++i) {
            if (coefficients[i] == 0)
                continue;
            for (std::size_t j = 0; j < other.coefficients.size(); ++j) {
                if (other.coefficients[j] == 0)
                    continue;
                if (i + j < result.size())
                    result[i + j] += coefficients[i] * other.coefficients[j];
                else
                    result[i + j - result.size()] -= coefficients[i] * other.coefficients[j];
            }
        }
        return Weight(std::move(result), denominator * other.denominator);
    }

    Weight inverse() const {
        if (zero())
            THROW_AUTOQ_ERROR("Attempted to invert a zero SWTA weight.");
        const auto& [a, b, c, d] = coefficients;
        if (b == 0 && c == 0 && d == 0)
            return Weight({denominator, 0, 0, 0}, a);
        Weight conjugate({a, -d, -c, -b}, denominator);
        Weight norm = *this * conjugate;
        auto other = norm;
        other.coefficients[1] = -other.coefficients[1];
        other.coefficients[3] = -other.coefficients[3];
        auto rational = norm * other;
        return conjugate * other * Weight({rational.denominator, 0, 0, 0},
                                         rational.coefficients[0]);
    }
};

class Weights {
public:
    Weights() {
        intern(Weight(0));
        intern(Weight(1));
    }

    Id intern(const Weight& value) {
        auto [it, inserted] = ids_.try_emplace(value, values_.size());
        if (inserted)
            values_.push_back(value);
        return it->second;
    }

    const Weight& value(Id id) const { return values_[id]; }
    std::size_t size() const { return values_.size(); }

    Id product(Id a, Id b) {
        if (!a || !b) return 0;
        if (a == 1) return b;
        if (b == 1) return a;
        return cached_binary(a, b, products_, std::multiplies<Weight>{});
    }

    Id sum(Id a, Id b) {
        if (!a) return b;
        if (!b) return a;
        return cached_binary(a, b, sums_, std::plus<Weight>{});
    }

    Id ratio(Id a, Id b) {
        if (!a || b == 1) return a;
        if (a == b) return 1;
        auto& inverse = inverses_[b];
        if (!inverse) inverse = intern(value(b).inverse());
        return product(a, inverse);
    }

private:
    using Cache = std::unordered_map<std::uint64_t, Id>;
    std::map<Weight, Id> ids_{};
    std::deque<Weight> values_{};
    Cache sums_{}, products_{};
    std::unordered_map<Id, Id> inverses_{};

    template <typename Op>
    Id cached_binary(Id a, Id b, Cache& cache, Op operation) {
        if (a > b) std::swap(a, b);
        auto key = (std::uint64_t{a} << 32) | b;
        auto [it, inserted] = cache.try_emplace(key, 0);
        if (inserted)
            it->second = intern(operation(value(a), value(b)));
        return it->second;
    }
};

template <typename Function>
void each_color(Tag colors, Function fn) {
    while (colors) {
        auto bit = Tag{1} << std::countr_zero(colors);
        fn(bit);
        colors ^= bit;
    }
}

struct InputRule {
    Tag colors;
    std::array<InputState, 2> children{};
    Weight amplitude{};
};

struct InputNode {
    int depth = -1;
    Tag colors = 0;
    std::vector<InputRule> rules{};

    const InputRule& select(Tag color) const {
        auto rule = std::find_if(rules.begin(), rules.end(),
                                 [color](const auto& rule) { return rule.colors & color; });
        if (rule == rules.end())
            THROW_AUTOQ_ERROR("No transition for the requested SWTA color.");
        return *rule;
    }
};

struct UnsupportedWeightedInput : AutoQError {
    explicit UnsupportedWeightedInput(const char* message)
        : AutoQError("[ERROR] " + AUTOQ_LOG_PREFIX + message) {}
};

struct InputGraph {
    int width;
    std::vector<InputState> roots;
    std::vector<InputNode> nodes;
    std::vector<std::vector<Tag>> palettes;

    explicit InputGraph(const ConcreteAutomata& source)
        : width(source.qubitNum), roots(source.finalStates), nodes(source.stateNum), palettes(width + 1) {
        if (source.hasLoop)
            throw UnsupportedWeightedInput("The weighted backend requires a finite layered automaton.");
        std::vector<Tag> palette_masks(width + 1);
        for (const auto& [key, states] : source.transitions) {
            if (!key.tag())
                continue;
            const auto& symbol = key.symbol();
            int depth = width;
            if (symbol.is_internal()) {
                if (symbol.qubit() < 1 || symbol.qubit() > width)
                    throw UnsupportedWeightedInput("Invalid qubit label in a weighted automaton.");
                depth = symbol.qubit().convert_to<int>() - 1;
            }
            InputRule rule{key.tag()};
            if (symbol.is_leaf()) {
                rule.amplitude = Weight::from_amplitude(symbol.complex);
            }
            palette_masks[depth] |= rule.colors;
            for (const auto& [state, sets] : states) {
                if (sets.size() != 1 || sets.begin()->size() != (symbol.is_internal() ? 2u : 0u))
                    throw UnsupportedWeightedInput("The weighted backend requires deterministic transitions for each color.");
                auto& node = nodes.at(state);
                if ((node.depth != -1 && node.depth != depth) || (node.colors & rule.colors))
                    throw UnsupportedWeightedInput("The weighted backend requires one layer and disjoint color choices per state.");
                node.depth = depth;
                node.colors |= rule.colors;
                if (symbol.is_internal())
                    std::copy(sets.begin()->begin(), sets.begin()->end(), rule.children.begin());
                node.rules.push_back(rule);
            }
        }
        for (int depth = 0; depth <= width; ++depth)
            each_color(palette_masks[depth], [&](Tag color) { palettes[depth].push_back(color); });
        for (const auto& node : nodes) {
            if (node.depth == -1 || node.depth == width)
                continue;
            for (const auto& rule : node.rules) {
                for (auto child : rule.children) {
                    const auto next = nodes.at(child).depth;
                    if (next != -1 && next != node.depth + 1)
                        throw UnsupportedWeightedInput("The weighted backend needs children at the next qubit level.");
                }
            }
        }
        for (auto root : roots) {
            if (nodes.at(root).depth > 0)
                throw UnsupportedWeightedInput("The weighted backend needs all roots at the first level.");
        }
    }
};

// A word belongs to the input domain only when every branch has a run.
// Keep only color transitions with an accepting suffix and share equal
// residual languages, even when they came from different frontiers.
class ColorDomain {
public:
    using Choices = std::vector<std::pair<std::size_t, Id>>;
    static constexpr Id empty = 0;
    static constexpr Id terminal = 1;

    explicit ColorDomain(const InputGraph& graph)
        : graph_(graph), masks_(graph.width + 1), complete_(graph.nodes.size()),
          full_suffix_(graph.width + 1), frontiers_(graph.width + 1),
          signatures_(graph.width + 1) {
        for (int depth = 0; depth <= graph.width; ++depth)
            for (auto color : graph.palettes[depth])
                masks_[depth] |= color;
    }

    Id from_root(InputState root) { return build({root}, 0); }
    const Choices& choices(Id state) const { return nodes_[state]; }

private:
    const InputGraph& graph_;
    std::vector<Tag> masks_;
    std::vector<std::optional<bool>> complete_;
    std::vector<std::optional<Id>> full_suffix_;
    std::vector<std::map<std::vector<InputState>, Id>> frontiers_;
    std::vector<std::map<Choices, Id>> signatures_;
    std::deque<Choices> nodes_{{}, {}};

    Id intern(int depth, Choices choices) {
        if (choices.empty())
            return empty;
        auto [it, inserted] = signatures_[depth].try_emplace(choices, nodes_.size());
        if (inserted)
            nodes_.push_back(std::move(choices));
        return it->second;
    }

    bool complete(InputState state, int depth) {
        const auto& node = graph_.nodes[state];
        if (node.depth != depth)
            return false;
        auto& result = complete_[state];
        if (!result) {
            result = (node.colors & masks_[depth]) == masks_[depth];
            if (*result && depth < graph_.width) {
                for (const auto& rule : node.rules) {
                    if ((rule.colors & masks_[depth])
                        && (!complete(rule.children[0], depth + 1)
                            || !complete(rule.children[1], depth + 1))) {
                        result = false;
                        break;
                    }
                }
            }
        }
        return *result;
    }

    Id full_suffix(int depth) {
        if (depth > graph_.width)
            return terminal;
        auto& result = full_suffix_[depth];
        if (!result) {
            Choices choices;
            const auto next = full_suffix(depth + 1);
            if (next != empty) {
                for (std::size_t index = 0; index < graph_.palettes[depth].size(); ++index)
                    choices.emplace_back(index, next);
            }
            result = intern(depth, std::move(choices));
        }
        return *result;
    }

    Id build(std::vector<InputState> states, int depth) {
        if (std::all_of(states.begin(), states.end(),
                        [&](InputState state) { return complete(state, depth); }))
            return full_suffix(depth);
        auto [it, inserted] = frontiers_[depth].try_emplace(std::move(states), empty);
        if (!inserted)
            return it->second;
        const auto& frontier = it->first;
        Tag common = masks_[depth];
        for (auto state : frontier)
            common &= graph_.nodes[state].colors;
        Choices choices;
        const auto& palette = graph_.palettes[depth];
        for (std::size_t index = 0; index < palette.size(); ++index) {
            auto color = palette[index];
            if (!(common & color))
                continue;
            Id next = terminal;
            if (depth < graph_.width) {
                std::vector<InputState> children;
                for (auto state : frontier) {
                    const auto& pair = graph_.nodes[state].select(color).children;
                    children.insert(children.end(), pair.begin(), pair.end());
                }
                std::sort(children.begin(), children.end());
                children.erase(std::unique(children.begin(), children.end()), children.end());
                next = build(std::move(children), depth + 1);
            }
            if (next != empty)
                choices.emplace_back(index, next);
        }
        it->second = intern(depth, std::move(choices));
        return it->second;
    }
};

struct Edge {
    Id node = 0;
    Id weight = 0;
    auto operator<=>(const Edge&) const = default;
};

using Matrix = std::array<std::array<Id, 2>, 2>;
using Node = std::vector<Edge>;

} // namespace

struct WeightedAutomata::Impl {
    InputGraph input;
    Weights weights{};
    std::vector<Edge> roots{};
    std::deque<Node> nodes{{}};
    std::vector<std::map<Node, Id>> unique;
    std::map<std::tuple<Id, Id, Id>, Edge> sums{};
    std::size_t collection_threshold = 32768;

    explicit Impl(const ConcreteAutomata& source)
        : input(source), unique(input.width + 1) {
        std::map<InputState, Edge> translated;
        auto translate = [&](auto&& visit, InputState state) -> Edge {
            auto [it, inserted] = translated.try_emplace(state);
            if (!inserted)
                return it->second;
            const auto& node = input.nodes[state];
            if (node.depth < 0)
                return {};
            Node edges(input.palettes[node.depth].size() * (node.depth == input.width ? 1 : 2));
            for (std::size_t i = 0; i < input.palettes[node.depth].size(); ++i) {
                auto color = input.palettes[node.depth][i];
                if (!(node.colors & color))
                    continue;
                const auto& rule = node.select(color);
                if (node.depth == input.width) {
                    edges[i].weight = weights.intern(rule.amplitude);
                } else {
                    for (std::size_t branch = 0; branch < 2; ++branch)
                        edges[2 * i + branch] = visit(visit, rule.children[branch]);
                }
            }
            it->second = normalize(node.depth, std::move(edges));
            return it->second;
        };
        for (auto root : input.roots)
            roots.push_back(translate(translate, root));
    }

    Edge normalize(int depth, Node edges) {
        auto pivot = std::find_if(edges.begin(), edges.end(), [](Edge edge) { return edge.weight != 0; });
        if (pivot == edges.end())
            return {};
        const auto scale = pivot->weight;
        for (auto& edge : edges)
            edge.weight = weights.ratio(edge.weight, scale);
        auto [it, inserted] = unique[depth].try_emplace(edges, nodes.size());
        if (inserted)
            nodes.push_back(std::move(edges));
        return {it->second, scale};
    }

    Edge scale(Edge edge, Id weight) {
        if (!weight || !edge.weight)
            return {};
        return {edge.node, weights.product(edge.weight, weight)};
    }

    Edge add(int depth, Edge a, Edge b) {
        if (!a.weight) return b;
        if (!b.weight) return a;
        if (a.node == b.node) {
            const auto weight = weights.sum(a.weight, b.weight);
            return weight ? Edge{a.node, weight} : Edge{};
        }
        if (a.node > b.node)
            std::swap(a, b);
        const auto relative = weights.ratio(b.weight, a.weight);
        auto [it, inserted] = sums.try_emplace({a.node, b.node, relative});
        if (inserted) {
            const auto& left = nodes[a.node];
            const auto& right = nodes[b.node];
            Node result(left.size());
            if (depth == input.width) {
                for (std::size_t i = 0; i < left.size(); ++i)
                    result[i].weight = weights.sum(left[i].weight,
                                                  weights.product(relative, right[i].weight));
            } else {
                for (std::size_t i = 0; i < left.size(); ++i)
                    result[i] = add(depth + 1, left[i], scale(right[i], relative));
            }
            it->second = normalize(depth, std::move(result));
        }
        return scale(it->second, a.weight);
    }

    void collect_unreachable() {
        if (nodes.size() + weights.size() < collection_threshold)
            return;
        std::vector<Id> node_ids(nodes.size()), weight_ids(weights.size());
        std::deque<Node> live_nodes{{}};
        std::vector<std::map<Node, Id>> live_unique(input.width + 1);
        Weights live_weights;
        auto copy = [&](auto&& visit, int depth, Edge edge) -> Edge {
            if (!edge.weight)
                return {};
            auto& weight = weight_ids[edge.weight];
            if (!weight)
                weight = live_weights.intern(weights.value(edge.weight));
            // A leaf coefficient has a weight but no successor.
            if (!edge.node)
                return {0, weight};
            auto& node = node_ids[edge.node];
            if (!node) {
                Node rewritten;
                for (auto child : nodes[edge.node])
                    rewritten.push_back(visit(visit, depth + 1, child));
                node = live_nodes.size();
                live_unique[depth].emplace(rewritten, node);
                live_nodes.push_back(std::move(rewritten));
            }
            return {node, weight};
        };
        auto live_roots = roots;
        for (auto& root : live_roots)
            root = copy(copy, 0, root);
        roots = std::move(live_roots);
        nodes = std::move(live_nodes);
        unique = std::move(live_unique);
        weights = std::move(live_weights);
        sums.clear();
        collection_threshold = std::max<std::size_t>(32768, 4 * (nodes.size() + weights.size()));
    }

    void apply(int target, Matrix matrix, std::vector<int> controls = {}) {
        if (target < 1 || target > input.width)
            THROW_AUTOQ_ERROR("The weighted gate target is outside the circuit.");
        --target;
        for (auto& control : controls) {
            if (control < 1 || control > input.width)
                THROW_AUTOQ_ERROR("A weighted gate control is outside the circuit.");
            --control;
            if (control == target)
                THROW_AUTOQ_ERROR("A weighted gate control equals its target.");
        }
        if (controls.size() == 2 && controls[0] == controls[1])
            THROW_AUTOQ_ERROR("A weighted gate has repeated controls.");
        std::sort(controls.begin(), controls.end());
        const auto last_control = controls.empty() ? -1 : controls.back();
        const bool has_later_controls = last_control > target;
        Matrix delta = matrix;
        if (has_later_controls) {
            const auto negative_one = weights.intern(Weight(-1));
            delta[0][0] = weights.sum(delta[0][0], negative_one);
            delta[1][1] = weights.sum(delta[1][1], negative_one);
        }
        auto controlled = [&](int depth) {
            return std::binary_search(controls.begin(), controls.end(), depth);
        };
        std::map<Id, Edge> projections, transformed;
        auto project = [&](auto&& visit, int depth, Edge source) -> Edge {
            if (!source.weight || depth > last_control)
                return source;
            auto [it, inserted] = projections.try_emplace(source.node);
            if (inserted) {
                Node edges = nodes[source.node];
                for (std::size_t i = 0; i < edges.size(); ++i) {
                    edges[i] = controlled(depth) && i % 2 == 0
                        ? Edge{} : visit(visit, depth + 1, edges[i]);
                }
                it->second = normalize(depth, std::move(edges));
            }
            return scale(it->second, source.weight);
        };
        auto transform = [&](auto&& visit, int depth, Edge source) -> Edge {
            if (!source.weight)
                return {};
            auto [it, inserted] = transformed.try_emplace(source.node);
            if (inserted) {
                Node edges = nodes[source.node];
                if (depth < target) {
                    for (std::size_t i = 0; i < edges.size(); ++i) {
                        if (!controlled(depth) || i % 2 != 0)
                            edges[i] = visit(visit, depth + 1, edges[i]);
                    }
                } else {
                    for (std::size_t i = 0; i < edges.size(); i += 2) {
                        std::array<Edge, 2> sources{edges[i], edges[i + 1]};
                        if (has_later_controls) {
                            for (auto& edge : sources)
                                edge = project(project, depth + 1, edge);
                        }
                        for (std::size_t row = 0; row < 2; ++row) {
                            auto value = add(depth + 1, scale(sources[0], delta[row][0]),
                                             scale(sources[1], delta[row][1]));
                            edges[i + row] = has_later_controls
                                ? add(depth + 1, edges[i + row], value) : value;
                        }
                    }
                }
                it->second = normalize(depth, std::move(edges));
            }
            return scale(it->second, source.weight);
        };
        for (auto& root : roots)
            root = transform(transform, 0, root);
        collect_unreachable();
    }

    Id coefficient(int value) { return weights.intern(Weight(value)); }
    Id coefficient(const Complex::Complex& value) { return weights.intern(Weight::from_amplitude(value)); }

    static constexpr Id conflicting_ratio = std::numeric_limits<Id>::max();

    // Zero here denotes an unconstrained ratio. Compared amplitudes that
    // are both zero contribute no equation.
    static Id combine_ratios(Id first, Id second) {
        if (first && second && first != second)
            return conflicting_ratio;
        return first ? first : second;
    }

    using PathState = std::pair<Id, InputState>;
    enum class PathCheck { Domain, Support, Exact };

    Id check_paths(const InputGraph& post, PathState initial,
                   const ColorDomain& domain, Id start, PathCheck check) {
        // Check domain inclusion even on zero-valued branches. On specified
        // leaves, check support and, in exact mode, the amplitude ratio.
        if (check == PathCheck::Domain)
            initial.first = 0;
        std::map<std::pair<Id, PathState>, Id> path_memo;
        auto one_path = [&](auto&& visit, Id words, PathState path, int depth) -> Id {
            auto [it, inserted] = path_memo.try_emplace(std::pair{words, path}, 0);
            if (!inserted)
                return it->second;
            auto& result = it->second;
            const auto [weighted, specified] = path;
            const auto& target = post.nodes[specified];
            if (target.depth != depth)
                return result = conflicting_ratio;
            for (auto [index, next] : domain.choices(words)) {
                auto color = input.palettes[depth][index];
                if (!(target.colors & color))
                    return result = conflicting_ratio;
                const auto& rule = target.select(color);
                if (depth == input.width) {
                    if (check == PathCheck::Domain)
                        continue;
                    auto actual = weighted ? nodes[weighted][index].weight : 0;
                    auto expected = weights.intern(rule.amplitude);
                    if (bool(actual) != bool(expected))
                        return result = conflicting_ratio;
                    if (check == PathCheck::Exact && actual)
                        result = combine_ratios(result, weights.ratio(actual, expected));
                } else {
                    for (std::size_t branch = 0; branch < 2; ++branch) {
                        auto edge = weighted ? nodes[weighted][2 * index + branch] : Edge{};
                        auto child = visit(visit, next, {edge.node, rule.children[branch]}, depth + 1);
                        if (child == conflicting_ratio)
                            return result = conflicting_ratio;
                        result = combine_ratios(result, weights.product(child, edge.weight));
                    }
                }
                if (result == conflicting_ratio)
                    break;
            }
            return result;
        };
        return one_path(one_path, start, initial, 0);
    }

    bool bounded_match(const InputGraph& post, InputState post_root, Edge root,
                       const ColorDomain& domain, Id start, bool exact) {
        if (start == ColorDomain::empty)
            return true;
        const PathState initial{root.node, post_root};
        const auto required = check_paths(post, initial, domain, start,
                                          exact ? PathCheck::Exact : PathCheck::Support);
        if (required == conflicting_ratio)
            return false;
        if (exact)
            return !required || weights.product(required, root.weight) == 1;
        if (!root.weight)
            return true;

        // Compare the ratios on two paths with the same color word. Each
        // product state summarizes the ratio of ratios over its suffixes.
        // The root factor cancels because both paths belong to the same tree.
        std::map<std::tuple<Id, PathState, PathState>, Id> pair_memo;
        auto two_paths = [&](auto&& visit, Id words, PathState left, PathState right,
                             int depth) -> Id {
            if (!left.first || !right.first)
                return 0;
            const bool reverse = right < left;
            if (reverse)
                std::swap(left, right);
            auto [it, inserted] = pair_memo.try_emplace({words, left, right}, 0);
            auto& result = it->second;
            if (inserted) {
                for (auto [index, next] : domain.choices(words)) {
                    auto color = input.palettes[depth][index];
                    const auto& a = post.nodes[left.second].select(color);
                    const auto& b = post.nodes[right.second].select(color);
                    if (depth == input.width) {
                        auto x = nodes[left.first][index].weight;
                        auto y = nodes[right.first][index].weight;
                        if (x && y) {
                            auto r1 = weights.ratio(x, weights.intern(a.amplitude));
                            auto r2 = weights.ratio(y, weights.intern(b.amplitude));
                            result = combine_ratios(result, weights.ratio(r1, r2));
                        }
                    } else {
                        for (std::size_t x = 0; x < 2 && result != conflicting_ratio; ++x) {
                            auto first = nodes[left.first][2 * index + x];
                            for (std::size_t y = 0; y < 2 && result != conflicting_ratio; ++y) {
                                auto second = nodes[right.first][2 * index + y];
                                auto suffix = visit(visit, next, {first.node, a.children[x]},
                                                    {second.node, b.children[y]}, depth + 1);
                                if (suffix == conflicting_ratio)
                                    result = conflicting_ratio;
                                else if (suffix)
                                    result = combine_ratios(result, weights.product(
                                        suffix, weights.ratio(first.weight, second.weight)));
                            }
                        }
                    }
                    if (result == conflicting_ratio)
                        break;
                }
            }
            return reverse && result && result != conflicting_ratio
                ? weights.ratio(1, result) : result;
        };
        const auto cross = two_paths(two_paths, start, initial, initial, 0);
        return cross == 0 || cross == 1;
    }

    bool invariant_match(const InputGraph& post, InputState post_root, Edge root,
                         const ColorDomain& domain, Id start, bool exact) {
        if (start == ColorDomain::empty)
            return true;
        const PathState initial{root.node, post_root};
        if (check_paths(post, initial, domain, start,
                        exact ? PathCheck::Domain : PathCheck::Support) == conflicting_ratio)
            return false;

        // Specialization of the SWTA zero-invariant procedure. A chosen
        // branch has at most one successor on each side, so the two active
        // coefficients form a vector of dimension two. For projective
        // inclusion we lift two synchronized paths to the cross products.
        using Vector = std::array<Id, 2>;
        struct Location {
            Id domain;
            PathState left;
            PathState right;
            auto operator<=>(const Location&) const = default;
        };
        struct Span {
            std::array<Vector, 2> basis{};
            unsigned rank = 0;
        };
        using Layer = std::map<Location, Span>;
        auto extend = [&](Layer& layer, Location location, Vector vector) {
            if (!vector[0] && !vector[1])
                return;
            if (!exact && location.right < location.left) {
                std::swap(location.left, location.right);
                std::swap(vector[0], vector[1]);
            }
            auto& span = layer[location];
            if (span.rank == 2)
                return;
            if (span.rank == 0) {
                span.basis[0] = vector;
                span.rank = 1;
            } else if (weights.product(span.basis[0][0], vector[1])
                       != weights.product(span.basis[0][1], vector[0])) {
                // Two independent vectors span the whole plane.
                span.basis = {Vector{1, 0}, Vector{0, 1}};
                span.rank = 2;
            }
        };
        auto next_edge = [&](PathState path, std::size_t color, std::size_t branch) {
            return path.first ? nodes[path.first][2 * color + branch] : Edge{};
        };
        auto leaf_weight = [&](PathState path, std::size_t color) {
            return path.first ? nodes[path.first][color].weight : Id{0};
        };

        Layer layer;
        extend(layer, {start, initial, exact ? PathState{} : initial},
               exact ? Vector{root.weight, 1} : Vector{1, 1});
        for (int depth = 0; depth <= input.width && !layer.empty(); ++depth) {
            Layer next;
            for (const auto& [location, span] : layer) {
                for (auto [index, successor] : domain.choices(location.domain)) {
                    const auto color = input.palettes[depth][index];
                    const auto& left = post.nodes[location.left.second].select(color);
                    const auto* right = exact ? nullptr : &post.nodes[location.right.second].select(color);
                    if (depth == input.width) {
                        auto positive = leaf_weight(location.left, index);
                        auto negative = weights.intern(left.amplitude);
                        if (right) {
                            positive = weights.product(positive, weights.intern(right->amplitude));
                            negative = weights.product(negative, leaf_weight(location.right, index));
                        }
                        for (unsigned i = 0; i < span.rank; ++i) {
                            const auto& vector = span.basis[i];
                            if (weights.product(vector[0], positive)
                                != weights.product(vector[1], negative))
                                return false;
                        }
                    } else {
                        auto follow = [&](std::size_t x, std::size_t y) {
                            const auto a = next_edge(location.left, index, x);
                            Location target{successor, {a.node, left.children[x]}, {}};
                            Id second = 1;
                            if (right) {
                                const auto b = next_edge(location.right, index, y);
                                if (!a.weight || !b.weight)
                                    return; // Support already ruled out one-sided zeros.
                                target.right = {b.node, right->children[y]};
                                second = b.weight;
                            }
                            for (unsigned i = 0; i < span.rank; ++i) {
                                const auto& vector = span.basis[i];
                                extend(next, target, {weights.product(vector[0], a.weight),
                                                      weights.product(vector[1], second)});
                            }
                        };
                        for (std::size_t x = 0; x < 2; ++x) {
                            follow(x, 0);
                            if (!exact)
                                follow(x, 1);
                        }
                    }
                }
            }
            layer = std::move(next);
        }
        return true;
    }

    bool included_in(const InputGraph& post, bool exact, WeightedInclusion algorithm) {
        constexpr Id conflict = conflicting_ratio;
        if (algorithm == WeightedInclusion::Dispatch)
            algorithm = post.roots.size() == 1 ? WeightedInclusion::LinearInvariant
                                              : WeightedInclusion::Automatic;
        if (algorithm != WeightedInclusion::Automatic && post.roots.size() != 1)
            THROW_AUTOQ_ERROR("An explicit SWTA inclusion algorithm requires one postcondition root.");
        // The roots share the color itinerary with their original input
        // automata. Numeric zero edges must not relax this domain check.
        std::vector<std::size_t> positions(input.width + 1);
        auto matches = [&](Edge root, InputState post_root, bool all_colors) {
            std::map<std::pair<Id, InputState>, Id> memo;
            auto compare = [&](auto&& visit, Edge edge, InputState b, int depth) -> Id {
                const auto& spec = post.nodes[b];
                if (spec.depth != depth)
                    return conflict;
                auto [it, inserted] = memo.try_emplace(std::pair{edge.node, b});
                if (inserted) {
                    Id ratio = 0; // No constraint on the common ratio yet.
                    auto require = [&](Id other) {
                        if (other == conflict || (ratio && other && ratio != other))
                            ratio = conflict;
                        else if (other)
                            ratio = other;
                    };
                    const auto start = all_colors ? 0 : positions[depth];
                    const auto end = all_colors ? input.palettes[depth].size() : start + 1;
                    for (auto index = start; index < end && ratio != conflict; ++index) {
                        const auto color = input.palettes[depth][index];
                        if (!(spec.colors & color)) {
                            ratio = conflict;
                            break;
                        }
                        const auto& rule = spec.select(color);
                        if (depth == input.width) {
                            const auto a = edge.node ? nodes[edge.node][index].weight : 0;
                            const auto b_value = weights.intern(rule.amplitude);
                            if (a && b_value)
                                require(weights.ratio(a, b_value));
                            else if (a || b_value)
                                ratio = conflict;
                        } else {
                            for (std::size_t branch = 0; branch < 2 && ratio != conflict; ++branch) {
                                auto child = edge.node ? nodes[edge.node][2 * index + branch] : Edge{};
                                require(visit(visit, child, rule.children[branch], depth + 1));
                            }
                        }
                    }
                    it->second = ratio;
                }
                const auto ratio = it->second;
                return ratio == conflict ? conflict : weights.product(ratio, edge.weight);
            };
            auto ratio = compare(compare, root, post_root, 0);
            return ratio != conflict && (!exact || ratio == 0 || ratio == 1);
        };
        auto visit_colors = [&](auto&& visit, const std::vector<InputState>& frontier,
                                Edge root, int depth) -> bool {
            Tag common = std::numeric_limits<Tag>::max();
            for (auto state : frontier)
                common &= input.nodes[state].colors;
            const auto& palette = input.palettes[depth];
            for (std::size_t i = 0; i < palette.size(); ++i) {
                auto color = palette[i];
                if (!(common & color))
                    continue;
                positions[depth] = i;
                if (depth == input.width) {
                    if (std::none_of(post.roots.begin(), post.roots.end(),
                                     [&](InputState b) { return matches(root, b, false); }))
                        return false;
                } else {
                    std::vector<InputState> next;
                    for (auto state : frontier) {
                        const auto& children = input.nodes[state].select(color).children;
                        next.insert(next.end(), children.begin(), children.end());
                    }
                    std::sort(next.begin(), next.end());
                    next.erase(std::unique(next.begin(), next.end()), next.end());
                    if (!visit(visit, next, root, depth + 1))
                        return false;
                }
            }
            return true;
        };
        std::optional<ColorDomain> domain;
        for (std::size_t i = 0; i < roots.size(); ++i) {
            // A match on the entire product of color palettes suffices, even
            // when the original input only accepts a subset of those words.
            if (algorithm == WeightedInclusion::Automatic
                && std::any_of(post.roots.begin(), post.roots.end(),
                            [&](InputState b) { return matches(roots[i], b, true); }))
                continue;
            if (post.roots.size() == 1) {
                if (!domain)
                    domain.emplace(input);
                auto accepted = domain->from_root(input.roots[i]);
                bool holds = algorithm == WeightedInclusion::LinearInvariant
                    ? invariant_match(post, post.roots.front(), roots[i], *domain, accepted, exact)
                    : bounded_match(post, post.roots.front(), roots[i], *domain, accepted, exact);
                if (!holds)
                    return false;
                continue;
            }
            // Several postcondition roots can cover different color words.
            if (!visit_colors(visit_colors, {input.roots[i]}, roots[i], 0))
                return false;
        }
        return true;
    }

    std::pair<std::size_t, std::size_t> size() const {
        std::set<std::pair<int, Id>> visited;
        std::size_t rule_count = 0;
        auto visit = [&](auto&& rec, int depth, Id node) -> void {
            if (!visited.emplace(depth, node).second)
                return;
            if (!node) {
                if (!input.palettes[depth].empty())
                    ++rule_count;
                if (depth < input.width)
                    rec(rec, depth + 1, 0);
            } else if (depth == input.width) {
                std::set<Id> leaf_weights;
                for (auto leaf : nodes[node])
                    leaf_weights.insert(leaf.weight);
                rule_count += leaf_weights.size();
            } else {
                const auto& edges = nodes[node];
                std::set<std::pair<Edge, Edge>> rules;
                for (std::size_t i = 0; i < edges.size(); i += 2) {
                    rules.emplace(edges[i], edges[i + 1]);
                    rec(rec, depth + 1, edges[i].node);
                    rec(rec, depth + 1, edges[i + 1].node);
                }
                rule_count += rules.size();
            }
        };
        for (auto root : roots)
            visit(visit, 0, root.node);
        return {visited.size(), rule_count};
    }
};

bool WeightedAutomata::supports(const ConcreteAutomata& pre, const ConcreteAutomata& post,
                                bool require_single_color_word) {
    if (post.qubitNum != pre.qubitNum && !post.finalStates.empty())
        return false;
    try {
        const InputGraph input(pre);
        const InputGraph spec(post);
        if (!require_single_color_word)
            return true;
        if (input.palettes != spec.palettes
            || !std::all_of(input.palettes.begin(), input.palettes.end(),
                            [](const auto& colors) { return colors.size() == 1; }))
            return false;

        // Independent-color LSTA inclusion implicitly permits a zero output.
        // With a single color word and unitary gates, it can only come from a zero input.
        std::vector<std::optional<bool>> nonzero(input.nodes.size());
        auto has_nonzero_leaf = [&](auto&& visit, InputState state) -> bool {
            auto& cached = nonzero[state];
            if (cached.has_value())
                return *cached;
            const auto& node = input.nodes[state];
            bool result = false;
            if (!node.rules.empty()) {
                const auto& rule = node.rules.front();
                result = node.depth == input.width ? !rule.amplitude.zero()
                    : visit(visit, rule.children[0]) || visit(visit, rule.children[1]);
            }
            cached = result;
            return result;
        };
        return std::all_of(input.roots.begin(), input.roots.end(),
                           [&](InputState root) { return has_nonzero_leaf(has_nonzero_leaf, root); });
    } catch (const UnsupportedWeightedInput&) {
        return false;
    }
}

WeightedAutomata::WeightedAutomata(const ConcreteAutomata& input)
    : impl_(std::make_unique<Impl>(input)) {}

WeightedAutomata::~WeightedAutomata() = default;

bool WeightedAutomata::equivalent(const std::string& first, const std::string& second, int width) {
    if (width < 1)
        THROW_AUTOQ_ERROR("Equivalence requires at least one qubit.");
    auto basis = ConcreteAutomata::basis(width);
    WeightedAutomata lhs(basis), rhs(basis);
    basis.execute(first, {}, {}, {}, &lhs);
    basis.execute(second, {}, {}, {}, &rhs);

    // Both graphs have the same complete color domain, with one color word
    // per input column. Normalization factors out the first nonzero entry
    // at each node. Only the single root factor may differ between unitaries.
    // Node and weight IDs are local to each graph, so compare weights by value.
    const auto& a = *lhs.impl_;
    const auto& b = *rhs.impl_;
    std::set<std::pair<Id, Id>> visited;
    std::vector<std::pair<Id, Id>> pending{{a.roots.front().node, b.roots.front().node}};
    while (!pending.empty()) {
        auto [u, v] = pending.back();
        pending.pop_back();
        if (!visited.emplace(u, v).second)
            continue;
        const auto& left = a.nodes[u];
        const auto& right = b.nodes[v];
        if (left.size() != right.size())
            return false;
        for (std::size_t i = 0; i < left.size(); ++i) {
            if (a.weights.value(left[i].weight) != b.weights.value(right[i].weight))
                return false;
            pending.emplace_back(left[i].node, right[i].node);
        }
    }
    return true;
}

bool WeightedAutomata::color_included_in(const ConcreteAutomata& post, bool exact,
                                         WeightedInclusion algorithm) const {
    if (post.qubitNum != impl_->input.width && !post.finalStates.empty())
        THROW_AUTOQ_ERROR("The weighted result and its postcondition have different qubit counts.");
    return impl_->included_in(InputGraph(post), exact, algorithm);
}

std::pair<std::size_t, std::size_t> WeightedAutomata::size() const { return impl_->size(); }

void WeightedAutomata::X(int target) { impl_->apply(target, {{{0, 1}, {1, 0}}}); }

void WeightedAutomata::Y(int target) {
    const auto i = Complex::Complex::Angle(Angle(1, 4));
    impl_->apply(target, {{{0, impl_->coefficient(Complex::Complex::Zero() - i)},
                           {impl_->coefficient(i), 0}}});
}

void WeightedAutomata::Z(int target) {
    impl_->apply(target, {{{1, 0}, {0, impl_->coefficient(-1)}}});
}

void WeightedAutomata::H(int target) {
    const auto a = Complex::Complex::One().divide_by_the_square_root_of_two();
    const auto p = impl_->coefficient(a);
    impl_->apply(target, {{{p, p}, {p, impl_->coefficient(Complex::Complex::Zero() - a)}}});
}

void WeightedAutomata::S(int target) {
    impl_->apply(target, {{{1, 0}, {0, impl_->coefficient(Complex::Complex::Angle(Angle(1, 4)))}}});
}

void WeightedAutomata::Sdg(int target) {
    impl_->apply(target, {{{1, 0}, {0, impl_->coefficient(Complex::Complex::Angle(Angle(-1, 4)))}}});
}

void WeightedAutomata::T(int target) {
    impl_->apply(target, {{{1, 0}, {0, impl_->coefficient(Complex::Complex::Angle(Angle(1, 8)))}}});
}

void WeightedAutomata::Tdg(int target) {
    impl_->apply(target, {{{1, 0}, {0, impl_->coefficient(Complex::Complex::Angle(Angle(-1, 8)))}}});
}

void WeightedAutomata::Rx(const Angle& theta, int target) {
    auto a = impl_->coefficient(Complex::Complex::One().multiply_cos(theta / 2));
    auto b = impl_->coefficient(Complex::Complex(-1).multiply_isin(theta / 2));
    impl_->apply(target, {{{a, b}, {b, a}}});
}

void WeightedAutomata::Ry(int target) {
    const auto a = Complex::Complex::One().divide_by_the_square_root_of_two();
    const auto p = impl_->coefficient(a);
    impl_->apply(target, {{{p, impl_->coefficient(Complex::Complex::Zero() - a)}, {p, p}}});
}

void WeightedAutomata::Rz(const Angle& theta, int target) {
    const auto l = impl_->coefficient(Complex::Complex::Angle(-theta / 2));
    const auto r = impl_->coefficient(Complex::Complex::Angle(theta / 2));
    impl_->apply(target, {{{l, 0}, {0, r}}});
}

void WeightedAutomata::CX(int control, int target) {
    impl_->apply(target, {{{0, 1}, {1, 0}}}, {control});
}

void WeightedAutomata::CZ(int control, int target) {
    impl_->apply(target, {{{1, 0}, {0, impl_->coefficient(-1)}}}, {control});
}

void WeightedAutomata::CH(int control, int target) {
    const auto a = Complex::Complex::One().divide_by_the_square_root_of_two();
    const auto p = impl_->coefficient(a);
    impl_->apply(target, {{{p, p}, {p, impl_->coefficient(Complex::Complex::Zero() - a)}}}, {control});
}

void WeightedAutomata::CK(int control, int target) {
    if (control <= target)
        THROW_AUTOQ_ERROR("We require c > t here.");
    // Match AutoQ's representation of CK, including its common factor 221.
    const auto scale = impl_->coefficient(221);
    const auto p = impl_->weights.ratio(impl_->coefficient(220), scale);
    const auto s = impl_->weights.ratio(impl_->coefficient(21), scale);
    const auto negative_s = impl_->weights.ratio(impl_->coefficient(-21), scale);
    impl_->apply(target, {{{p, negative_s}, {s, p}}}, {control});
    const auto output_scale = impl_->coefficient(221);
    for (auto& root : impl_->roots)
        root = impl_->scale(root, output_scale);
}

void WeightedAutomata::CCX(int first, int second, int target) {
    impl_->apply(target, {{{0, 1}, {1, 0}}}, {first, second});
}

void WeightedAutomata::Swap(int first, int second) {
    CX(first, second);
    CX(second, first);
    CX(first, second);
}

} // namespace AUTOQ
