#ifndef AUTOQ_WEIGHTED_HH
#define AUTOQ_WEIGHTED_HH

#include "autoq/aut_description.hh"
#include <memory>

namespace AUTOQ {

enum class WeightedInclusion {
    Dispatch,
    Automatic,
    Product,
    LinearInvariant,
};

// Finite, concrete SWTA with one weighted successor on each branch.
// Linear combinations are evaluated and normalized as the gates are applied.
class WeightedAutomata {
public:
    static bool supports(const ConcreteAutomata& pre, const ConcreteAutomata& post,
                         bool require_single_color_word);
    // Compare both circuits on the complete computational basis, allowing
    // only a single phase shared by all columns of the operator.
    static bool equivalent(const std::string& first, const std::string& second, int width);
    explicit WeightedAutomata(const ConcreteAutomata& input);
    ~WeightedAutomata();

    bool color_included_in(const ConcreteAutomata& post, bool exact = false,
                           WeightedInclusion algorithm = WeightedInclusion::Dispatch) const;
    std::pair<std::size_t, std::size_t> size() const;

    void X(int target);
    void Y(int target);
    void Z(int target);
    void H(int target);
    void S(int target);
    void Sdg(int target);
    void T(int target);
    void Tdg(int target);
    void Rx(const boost::rational<boost::multiprecision::cpp_int>& theta, int target);
    void Ry(int target);
    void Rz(const boost::rational<boost::multiprecision::cpp_int>& theta, int target);
    void CX(int control, int target);
    void CZ(int control, int target);
    void CH(int control, int target);
    void CK(int control, int target);
    void CCX(int first, int second, int target);
    void Swap(int first, int second);

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace AUTOQ

#endif
