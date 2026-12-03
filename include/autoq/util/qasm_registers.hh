#ifndef AUTOQ_UTIL_QASM_REGISTERS_HH
#define AUTOQ_UTIL_QASM_REGISTERS_HH

#include "autoq/error.hh"
#include "autoq/util/string.hh"
#include <cctype>
#include <fstream>
#include <optional>
#include <regex>
#include <string>
#include <vector>

namespace AUTOQ {

// One quantum register in source order. offset is the flattened global index of [0].
struct QasmRegister {
    std::string name;
    int offset;
    int size;
    QasmRegister() : name(), offset(0), size(0) {}
};

inline bool is_register_name(const std::string& text) {
    if (text.empty()) return false;
    const unsigned char first = static_cast<unsigned char>(text[0]);
    if (!std::isalpha(first) && text[0] != '_') return false;
    for (unsigned char ch : text) {
        if (!std::isalnum(ch) && ch != '_') return false;
    }
    return true;
}

namespace detail {

inline std::string strip_line_comment(std::string line) {
    const auto comment = line.find("//");
    if (comment != std::string::npos) line = line.substr(0, comment);
    return AUTOQ::String::trim(line);
}

inline bool starts_with(const std::string& text, const char* prefix) {
    return text.rfind(prefix, 0) == 0;
}

}  // namespace detail

// nullopt when the line is not a declaration. Throws when it looks like one but is malformed.
inline std::optional<QasmRegister> parse_qasm_register(const std::string& raw_line) {
    const std::string line = detail::strip_line_comment(raw_line);
    if (!detail::starts_with(line, "qreg ") && !detail::starts_with(line, "qubit")) return std::nullopt;
    static const std::regex qubit_decl(R"(qubit(\s*\[\s*(\d+)\s*\])?\s+([A-Za-z_]\w*)\s*;?)");
    static const std::regex qreg_decl(R"(qreg\s+([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\]\s*;?)");
    std::smatch match;
    QasmRegister reg;
    if (std::regex_match(line, match, qubit_decl)) {
        reg.name = match.str(3);
        reg.size = match[2].matched ? std::stoi(match.str(2)) : 1;
    } else if (std::regex_match(line, match, qreg_decl)) {
        reg.name = match.str(1);
        reg.size = std::stoi(match.str(2));
    } else {
        THROW_AUTOQ_ERROR("Unsupported qubit declaration: " + line);
    }
    if (reg.size <= 0) THROW_AUTOQ_ERROR("A quantum register must have at least one qubit: " + line);
    if (!is_register_name(reg.name)) THROW_AUTOQ_ERROR("Invalid quantum register name: " + line);
    return reg;
}

inline std::vector<QasmRegister> read_qasm_registers(const std::string& path) {
    std::ifstream in(path);
    if (!in.is_open()) THROW_AUTOQ_ERROR("Unable to open the circuit file " + path + ".");
    std::vector<QasmRegister> registers;
    int declared = 0;
    std::string raw;
    while (std::getline(in, raw)) {
        const std::string line = detail::strip_line_comment(raw);
        if (line.empty() || detail::starts_with(line, "/*")) continue;
        if (detail::starts_with(line, "STOP")) break;
        auto reg = parse_qasm_register(line);
        if (!reg) continue;
        for (const QasmRegister& existing : registers) {
            if (existing.name == reg->name)
                THROW_AUTOQ_ERROR("Quantum register declared twice: " + line);
        }
        reg->offset = declared;
        declared += reg->size;
        registers.push_back(*reg);
    }
    return registers;
}

// Rewrites known register operands name[i] to q[global]. Classical name[i] is left as written.
inline std::string flatten_qasm_registers(const std::string& line, const std::vector<QasmRegister>& registers) {
    if (registers.empty()) return line;
    static const std::regex operand(R"(([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\])");
    std::string out;
    auto last = line.cbegin();
    for (std::sregex_iterator it(line.begin(), line.end(), operand), end; it != end; ++it) {
        const std::string name = it->str(1);
        const QasmRegister* reg = nullptr;
        for (const QasmRegister& candidate : registers) {
            if (candidate.name == name) {
                reg = &candidate;
                break;
            }
        }
        const auto start = line.cbegin() + it->position(0);
        out.append(last, start);
        if (reg == nullptr) {
            out.append(start, start + it->length(0));
        } else {
            const int idx = std::stoi(it->str(2));
            if (idx < 0 || idx >= reg->size)
                THROW_AUTOQ_ERROR("Qubit index is out of range for register " + name + ": " + line);
            out += "q[" + std::to_string(reg->offset + idx) + "]";
        }
        last = start + it->length(0);
    }
    out.append(last, line.cend());
    return out;
}

}  // namespace AUTOQ

#endif
