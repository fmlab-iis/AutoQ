#ifndef AUTOQ_AQHL_AST_HH
#define AUTOQ_AQHL_AST_HH

#include <algorithm>
#include <cstddef>
#include <fstream>
#include <optional>
#include <regex>
#include <string>
#include <utility>
#include <vector>
#include "autoq/error.hh"
#include "autoq/util/string.hh"

// Structured program for aqhl. Supported: gate lines, 'reset q[i];' and
// 'reset q;' (OpenQASM 3 resetStatement; a whole-register reset is expanded into
// one reset per qubit), and 'var = measure q[i];' immediately followed by
// if / if-else / while (as in the control_mini benchmarks). The guard
// measurement is repeated as the last line of every while body, exactly as
// AutoQ's execute requires; it is removed from the body here and becomes part
// of the While statement.
//
// Several quantum registers are flattened while parsing: registers are laid out
// in declaration order (qubit[1] p; qubit[2] q; gives p[0]=0, q[0]=1, q[1]=2).
// The mapping lives only inside the parser. The qasm file is not modified; the
// text handed to single_gate_execute is rewritten in memory so that every
// operand name[i] becomes q[global index]. Proof trees keep the original text.
//
// The .hsl files may reorder the qubits (qubit_permutation). Gate operands are
// permuted by single_gate_execute; the guard qubit of if / while and the qubit
// of reset are permuted here with the same rule, 1 + perm[global index], so a
// measurement or a reset acts on the same automaton level as the gates do.
namespace AUTOQ::AQHL {
struct Stmt;
using Block = std::vector<Stmt>;
enum class StmtKind { Gate, If, While, Reset };

struct Stmt {
    StmtKind kind = StmtKind::Gate;
    std::string text;     // gate line with flattened operands (single_gate_execute needs the ';')
    std::string display;  // text shown in proof trees (original register names)
    int qubit = 0;        // 1-based automaton level of the guard qubit or the reset qubit
    bool negate = false;  // guard written as (!var)
    Block then_block;
    Block else_block;
    Block body;
};

namespace detail {
inline bool starts_with(const std::string& s, const char* prefix) {
    return s.rfind(prefix, 0) == 0;
}

inline std::string erase_spaces(std::string s) {
    s.erase(std::remove(s.begin(), s.end(), ' '), s.end());
    return s;
}
} // namespace detail

inline std::vector<std::string> read_lines(const std::string& path) {
    std::ifstream in(path);
    if (!in.is_open()) THROW_AUTOQ_ERROR("Unable to open the circuit file " + path + ".");
    std::vector<std::string> lines;
    std::string raw;
    while (std::getline(in, raw)) {
        const auto comment = raw.find("//");
        if (comment != std::string::npos) raw = raw.substr(0, comment);
        const std::string line = AUTOQ::String::trim(raw);
        if (line.empty() || detail::starts_with(line, "/*")) continue;
        if (detail::starts_with(line, "STOP")) break;
        lines.push_back(line);
    }
    return lines;
}

class Parser {
public:
    Parser(std::vector<std::string> lines, int qubits, std::vector<int> perm = {})
        : lines_(std::move(lines)), pos_(0), qubits_(qubits), declared_(0), pending_(), trailing_(),
          registers_(), perm_(std::move(perm)), measure_(R"QRE(([^ ]+) *= *measure.*\[(\d+)\])QRE"),
          measure_operand_(R"QRE(measure\s+([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\])QRE"),
          reset_(R"QRE(reset\s+([A-Za-z_]\w*)\s*(\[\s*(\d+)\s*\])?\s*;)QRE"),
          qubit_decl_(R"QRE(qubit(\s*\[\s*(\d+)\s*\])?\s+([A-Za-z_]\w*)\s*;)QRE"),
          qreg_decl_(R"QRE(qreg\s+([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\]\s*;)QRE"),
          operand_(R"QRE(([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\])QRE") {}

    Block parse_program() {
        Block block = parse_block();
        if (pos_ < lines_.size()) THROW_AUTOQ_ERROR("Unmatched } in the circuit.");
        if (pending_ || trailing_)
            THROW_AUTOQ_ERROR("A measurement must be followed by if or while.");
        if (!registers_.empty() && declared_ != qubits_)
            THROW_AUTOQ_ERROR("The qubit count in the circuit differs from the precondition.");
        return block;
    }

private:
    struct Guard {
        std::string var;
        int qubit = 0;
        std::string text;
    };

    struct Register {
        std::string name;
        int offset = 0;
        int size = 0;
    };

    std::vector<std::string> lines_;
    std::size_t pos_;
    int qubits_;
    int declared_;
    std::optional<Guard> pending_;
    std::optional<std::string> trailing_;
    std::vector<Register> registers_;
    std::vector<int> perm_;
    std::regex measure_;
    std::regex measure_operand_;
    std::regex reset_;
    std::regex qubit_decl_;
    std::regex qreg_decl_;
    std::regex operand_;

    // 1-based automaton level of a 0-based global index: the rule that
    // single_gate_execute applies to gate operands. Without a permutation the
    // level is the index itself.
    int level(int index) const {
        if (perm_.empty()) return 1 + index;
        if (index < 0 || static_cast<std::size_t>(index) >= perm_.size())
            THROW_AUTOQ_ERROR("Qubit index " + std::to_string(index) + " is outside the qubit permutation.");
        return 1 + perm_[static_cast<std::size_t>(index)];
    }

    const Register* find_register(const std::string& name) const {
        for (const Register& r : registers_)
            if (r.name == name) return &r;
        return nullptr;
    }

    // 0-based global index of name[idx]. Without any declaration the circuit is
    // treated as one anonymous register.
    int global_index(const std::string& name, int idx, const std::string& line) const {
        if (registers_.empty()) {
            if (idx >= qubits_) THROW_AUTOQ_ERROR("Qubit index is out of range: " + line);
            return idx;
        }
        const Register* r = find_register(name);
        if (!r) THROW_AUTOQ_ERROR("Unknown quantum register " + name + " in: " + line);
        if (idx >= r->size) THROW_AUTOQ_ERROR("Qubit index is out of range for register " + name + ": " + line);
        return r->offset + idx;
    }

    // Rewrites every register operand name[i] to q[global index]; other text is kept.
    std::string flatten(const std::string& line) const {
        if (registers_.empty()) return line;
        std::string out;
        auto last = line.cbegin();
        for (std::sregex_iterator it(line.begin(), line.end(), operand_), end; it != end; ++it) {
            const auto start = line.cbegin() + it->position(0);
            out.append(last, start);
            out += "q[" + std::to_string(global_index(it->str(1), std::stoi(it->str(2)), line)) + "]";
            last = start + it->length(0);
        }
        out.append(last, line.cend());
        return out;
    }

    void parse_declaration() {
        const std::string line = lines_[pos_];
        std::smatch m;
        std::string name;
        int size = 0;
        if (std::regex_match(line, m, qubit_decl_)) {
            name = m.str(3);
            size = m[2].matched ? std::stoi(m.str(2)) : 1;
        } else if (std::regex_match(line, m, qreg_decl_)) {
            name = m.str(1);
            size = std::stoi(m.str(2));
        } else {
            THROW_AUTOQ_ERROR("Unsupported qubit declaration: " + line);
        }
        if (size <= 0) THROW_AUTOQ_ERROR("A quantum register must have at least one qubit: " + line);
        if (find_register(name)) THROW_AUTOQ_ERROR("Quantum register declared twice: " + line);
        Register r;
        r.name = name;
        r.offset = declared_;
        r.size = size;
        registers_.push_back(r);
        declared_ += size;
        ++pos_;
    }

    Block parse_block() {
        Block block;
        while (pos_ < lines_.size()) {
            const std::string& line = lines_[pos_];
            if (detail::starts_with(line, "}")) break;
            if (detail::starts_with(line, "OPENQASM") || detail::starts_with(line, "include ") ||
                detail::starts_with(line, "bit") || detail::starts_with(line, "PRINT_")) {
                ++pos_;
                continue;
            }
            if (detail::starts_with(line, "qreg ") || detail::starts_with(line, "qubit")) {
                parse_declaration();
                continue;
            }
            if (line.find("measure") != std::string::npos) {
                parse_measure();
                continue;
            }
            if (detail::starts_with(line, "if")) {
                block.push_back(parse_if());
                continue;
            }
            if (detail::starts_with(line, "while")) {
                block.push_back(parse_while());
                continue;
            }
            if (detail::starts_with(line, "reset")) {
                parse_reset(block);
                continue;
            }
            if (detail::starts_with(line, "for ") || detail::starts_with(line, "for(") ||
                detail::starts_with(line, "gate ") || detail::starts_with(line, "else"))
                THROW_AUTOQ_ERROR("aqhl does not support this line yet: " + line);
            if (pending_) THROW_AUTOQ_ERROR("A measurement must be followed by if or while: " + line);
            Stmt s;
            s.kind = StmtKind::Gate;
            s.text = flatten(line);
            s.display = line;
            while (!s.display.empty() && (s.display.back() == ';' || s.display.back() == ' '))
                s.display.pop_back();
            block.push_back(std::move(s));
            ++pos_;
        }
        if (pending_ && pos_ < lines_.size() && detail::starts_with(lines_[pos_], "}")) {
            trailing_ = pending_->text;
            pending_.reset();
        }
        return block;
    }

    // reset name[i];  or  reset name;  (the latter resets every qubit of that register).
    void parse_reset(Block& block) {
        const std::string line = lines_[pos_];
        if (pending_) THROW_AUTOQ_ERROR("A measurement must be followed by if or while: " + line);
        std::smatch m;
        if (!std::regex_match(line, m, reset_))
            THROW_AUTOQ_ERROR("Unsupported reset operand (expected reset name[i]; or reset name;): " + line);
        const std::string name = m.str(1);
        std::vector<std::pair<int, int>> targets;  // (global index, index shown to the user)
        if (m[2].matched) {
            const int index = std::stoi(m.str(3));
            targets.emplace_back(global_index(name, index, line), index);
        } else if (registers_.empty()) {
            for (int i = 0; i < qubits_; ++i) targets.emplace_back(i, i);
        } else {
            const Register* r = find_register(name);
            if (!r) THROW_AUTOQ_ERROR("Unknown quantum register " + name + " in: " + line);
            for (int i = 0; i < r->size; ++i) targets.emplace_back(r->offset + i, i);
        }
        for (const auto& target : targets) {
            Stmt s;
            s.kind = StmtKind::Reset;
            s.qubit = level(target.first);
            s.text = line;
            s.display = "reset " + name + "[" + std::to_string(target.second) + "]";
            block.push_back(std::move(s));
        }
        ++pos_;
    }

    void parse_measure() {
        if (pending_) THROW_AUTOQ_ERROR("Two consecutive measurements are not supported.");
        const std::string& line = lines_[pos_];
        std::smatch m;
        std::smatch operand;
        if (!std::regex_search(line, m, measure_) || !std::regex_search(line, operand, measure_operand_))
            THROW_AUTOQ_ERROR("Expected a measure assignment (var = measure reg[i];) in: " + line);
        const int index = global_index(operand.str(1), std::stoi(operand.str(2)), line);
        Guard g;
        g.var = m.str(1);
        g.qubit = level(index);
        g.text = detail::erase_spaces(line);
        pending_ = g;
        ++pos_;
    }

    Guard take_guard(const std::string& header, bool& negate, std::string& expr) {
        const auto l = header.find('(');
        const auto r = (l == std::string::npos) ? std::string::npos : header.find(')', l);
        if (l == std::string::npos || r == std::string::npos || header.find('{') == std::string::npos)
            THROW_AUTOQ_ERROR("Expected a guard (var) followed by { in: " + header);
        expr = AUTOQ::String::trim(header.substr(l + 1, r - l - 1));
        std::string var = expr;
        negate = !var.empty() && var[0] == '!';
        if (negate) var = AUTOQ::String::trim(var.substr(1));
        if (!pending_ || pending_->var != var)
            THROW_AUTOQ_ERROR("The guard must be measured immediately before it is used: " + header);
        Guard g = *pending_;
        pending_.reset();
        return g;
    }

    // Consumes a line starting with '}'. Returns true if it is '} else {'.
    bool consume_close() {
        if (pos_ >= lines_.size() || !detail::starts_with(lines_[pos_], "}"))
            THROW_AUTOQ_ERROR("Missing } in the circuit.");
        const std::string rest = AUTOQ::String::trim(lines_[pos_].substr(1));
        ++pos_;
        if (rest.empty()) return false;
        if (detail::erase_spaces(rest) == "else{") return true;
        THROW_AUTOQ_ERROR("Unsupported text after }: " + rest);
    }

    void require_no_trailing() {
        if (trailing_)
            THROW_AUTOQ_ERROR("A measurement inside a block must be followed by if or while.");
    }

    Stmt parse_if() {
        bool negate = false;
        std::string expr;
        const Guard g = take_guard(lines_[pos_], negate, expr);
        ++pos_;
        Stmt s;
        s.kind = StmtKind::If;
        s.qubit = g.qubit;
        s.negate = negate;
        s.display = "if (" + expr + ") {...}";
        s.text = s.display;
        s.then_block = parse_block();
        require_no_trailing();
        bool has_else = consume_close();
        if (!has_else && pos_ < lines_.size() && detail::starts_with(lines_[pos_], "else")) {
            if (detail::erase_spaces(lines_[pos_]) != "else{")
                THROW_AUTOQ_ERROR("Unsupported else form: " + lines_[pos_]);
            ++pos_;
            has_else = true;
        }
        if (has_else) {
            s.else_block = parse_block();
            require_no_trailing();
            if (consume_close()) THROW_AUTOQ_ERROR("else-if chains are not supported.");
        }
        return s;
    }

    Stmt parse_while() {
        bool negate = false;
        std::string expr;
        const Guard g = take_guard(lines_[pos_], negate, expr);
        ++pos_;
        Stmt s;
        s.kind = StmtKind::While;
        s.qubit = g.qubit;
        s.negate = negate;
        s.display = "while (" + expr + ") {...}";
        s.text = s.display;
        trailing_.reset();
        s.body = parse_block();
        if (!trailing_ || *trailing_ != g.text)
            THROW_AUTOQ_ERROR("The while loop guard must be repeated at the end of the loop body.");
        trailing_.reset();
        if (consume_close()) THROW_AUTOQ_ERROR("else after while is not allowed.");
        return s;
    }
};

inline std::size_t count_gates(const Block& block) {
    std::size_t n = 0;
    for (const Stmt& s : block) {
        if (s.kind == StmtKind::Gate || s.kind == StmtKind::Reset) ++n;
        else n += count_gates(s.then_block) + count_gates(s.else_block) + count_gates(s.body);
    }
    return n;
}
} // namespace AUTOQ::AQHL
#endif
