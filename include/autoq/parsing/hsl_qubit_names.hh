#ifndef AUTOQ_PARSING_HSL_QUBIT_NAMES_HH
#define AUTOQ_PARSING_HSL_QUBIT_NAMES_HH

#include "autoq/error.hh"
#include "autoq/util/qasm_registers.hh"
#include "autoq/util/string.hh"
#include <algorithm>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace AUTOQ::Parsing {

struct NamedFactor {
    std::string body;
    std::string name;
};

namespace detail {

inline std::vector<std::string> split_top_level_tensor(const std::string& expr) {
    const std::string separator = " ⊗ ";
    std::vector<std::string> factors;
    int depth = 0;
    std::size_t start = 0;
    for (std::size_t i = 0; i < expr.size();) {
        const char ch = expr[i];
        if (ch == '{') {
            ++depth;
            ++i;
            continue;
        }
        if (ch == '}') {
            --depth;
            ++i;
            continue;
        }
        if (depth == 0 && expr.compare(i, separator.size(), separator) == 0) {
            factors.push_back(AUTOQ::String::trim(expr.substr(start, i - start)));
            i += separator.size();
            start = i;
            continue;
        }
        ++i;
    }
    factors.push_back(AUTOQ::String::trim(expr.substr(start)));
    return factors;
}

inline NamedFactor split_factor_name(const std::string& factor) {
    const auto brace = factor.rfind('}');
    if (brace == std::string::npos)
        THROW_AUTOQ_ERROR("A tensor factor does not end with a set: " + factor);
    NamedFactor result;
    result.body = AUTOQ::String::trim(factor.substr(0, brace + 1));
    result.name = AUTOQ::String::trim(factor.substr(brace + 1));
    if (!result.name.empty() && !AUTOQ::is_register_name(result.name))
        THROW_AUTOQ_ERROR("Invalid qubit name \"" + result.name + "\".");
    return result;
}

// A written name covers the unnamed factors on its left, up to the previous written name.
inline void inherit_names_from_the_right(std::vector<NamedFactor>& factors) {
    std::string carry;
    bool any = false;
    for (std::size_t n = factors.size(); n > 0; --n) {
        NamedFactor& factor = factors[n - 1];
        if (!factor.name.empty()) {
            carry = factor.name;
            any = true;
        } else if (!carry.empty()) {
            factor.name = carry;
        }
    }
    if (!any) return;
    for (const NamedFactor& factor : factors) {
        if (factor.name.empty())
            THROW_AUTOQ_ERROR("A tensor factor has no qubit name.");
    }
}

inline void reorder_by_registers(std::vector<NamedFactor>& factors, const std::vector<AUTOQ::QasmRegister>& registers) {
    if (registers.empty())
        THROW_AUTOQ_ERROR("Qubit names require quantum register declarations in the circuit.");
    std::map<std::string, int> index_of;
    for (std::size_t i = 0; i < registers.size(); ++i) index_of[registers[i].name] = static_cast<int>(i);
    std::vector<std::size_t> order(factors.size());
    for (std::size_t i = 0; i < order.size(); ++i) order[i] = i;
    for (const NamedFactor& factor : factors) {
        if (!index_of.count(factor.name))
            THROW_AUTOQ_ERROR("Unknown qubit name \"" + factor.name + "\".");
    }
    std::sort(order.begin(), order.end(), [&](std::size_t left, std::size_t right) {
        const int left_index = index_of.at(factors[left].name);
        const int right_index = index_of.at(factors[right].name);
        if (left_index != right_index) return left_index < right_index;
        return left < right;
    });
    std::vector<NamedFactor> sorted;
    sorted.reserve(factors.size());
    for (std::size_t i : order) sorted.push_back(std::move(factors[i]));
    factors = std::move(sorted);
}

}  // namespace detail

// Expands nothing. The argument is the string produced by the power-expansion pass,
// whose suffixes are the names written on tensor factors.
inline std::vector<NamedFactor> resolve_hsl_factors(const std::string& expanded, const std::vector<AUTOQ::QasmRegister>& registers, bool reorder) {
    std::vector<NamedFactor> factors;
    for (const std::string& piece : detail::split_top_level_tensor(expanded)) {
        if (piece.empty()) THROW_AUTOQ_ERROR("An empty tensor factor.");
        factors.push_back(detail::split_factor_name(piece));
    }
    detail::inherit_names_from_the_right(factors);
    const bool named = !factors.empty() && !factors.front().name.empty();
    if (named && reorder) detail::reorder_by_registers(factors, registers);
    return factors;
}

inline bool factors_are_named(const std::vector<NamedFactor>& factors) {
    return !factors.empty() && !factors.front().name.empty();
}

// Drops suffixes and keeps the written order. Used when a single *.hsl is parsed with no circuit.
inline std::string strip_hsl_qubit_names(const std::string& expanded) {
    const std::vector<NamedFactor> factors = resolve_hsl_factors(expanded, {}, false);
    if (!factors_are_named(factors)) return expanded;
    std::string joined;
    for (const NamedFactor& factor : factors) {
        if (!joined.empty()) joined += " ⊗ ";
        joined += factor.body;
    }
    return joined;
}

}  // namespace AUTOQ::Parsing

#endif
