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
namespace AUTOQ::AQHL {
struct Stmt;
using Block = std::vector<Stmt>;
enum class StmtKind { Gate, If, While, Reset };

struct Stmt {
    StmtKind kind = StmtKind::Gate;
    std::string text;     // gate line as written (single_gate_execute needs the ';')
    std::string display;  // text shown in proof trees
    int qubit = 0;        // 1-based position of the guard qubit or the reset qubit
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
    Parser(std::vector<std::string> lines, int qubits)
        : lines_(std::move(lines)), pos_(0), qubits_(qubits), pending_(), trailing_(),
          digit_(R"QRE(\d+)QRE"), measure_(R"QRE(([^ ]+) *= *measure.*\[(\d+)\])QRE"),
          reset_(R"QRE(reset\s+([A-Za-z_]\w*)\s*(\[\s*(\d+)\s*\])?\s*;)QRE") {}

    Block parse_program() {
        Block block = parse_block();
        if (pos_ < lines_.size()) THROW_AUTOQ_ERROR("Unmatched } in the circuit.");
        if (pending_ || trailing_)
            THROW_AUTOQ_ERROR("A measurement must be followed by if or while.");
        return block;
    }

private:
    struct Guard {
        std::string var;
        int qubit = 0;
        std::string text;
    };

    std::vector<std::string> lines_;
    std::size_t pos_;
    int qubits_;
    std::optional<Guard> pending_;
    std::optional<std::string> trailing_;
    std::regex digit_;
    std::regex measure_;
    std::regex reset_;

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
                std::sregex_iterator it(line.begin(), line.end(), digit_), end;
                for (; it != end; ++it)
                    if (std::stoi(it->str()) != qubits_)
                        THROW_AUTOQ_ERROR("The qubit count in the circuit differs from the precondition.");
                ++pos_;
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
            s.text = line;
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

    // reset name[i];  or  reset name;  (the latter resets every qubit).
    void parse_reset(Block& block) {
        const std::string line = lines_[pos_];
        if (pending_) THROW_AUTOQ_ERROR("A measurement must be followed by if or while: " + line);
        std::smatch m;
        if (!std::regex_match(line, m, reset_))
            THROW_AUTOQ_ERROR("Unsupported reset operand (expected reset name[i]; or reset name;): " + line);
        const std::string name = m.str(1);
        std::vector<int> targets;
        if (m[2].matched) {
            const int index = std::stoi(m.str(3));
            if (index >= qubits_) THROW_AUTOQ_ERROR("Reset qubit index is out of range: " + line);
            targets.push_back(index);
        } else {
            for (int i = 0; i < qubits_; ++i) targets.push_back(i);
        }
        for (const int index : targets) {
            Stmt s;
            s.kind = StmtKind::Reset;
            s.qubit = 1 + index;
            s.text = line;
            s.display = "reset " + name + "[" + std::to_string(index) + "]";
            block.push_back(std::move(s));
        }
        ++pos_;
    }

    void parse_measure() {
        if (pending_) THROW_AUTOQ_ERROR("Two consecutive measurements are not supported.");
        const std::string& line = lines_[pos_];
        std::smatch m;
        if (!std::regex_search(line, m, measure_))
            THROW_AUTOQ_ERROR("Expected a measure assignment (var = measure ...[n]) in: " + line);
        const int index = std::stoi(m.str(2));
        if (index >= qubits_) THROW_AUTOQ_ERROR("Measured qubit index is out of range: " + line);
        Guard g;
        g.var = m.str(1);
        g.qubit = 1 + index;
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
