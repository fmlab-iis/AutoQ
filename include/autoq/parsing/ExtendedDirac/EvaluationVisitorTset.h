// Included inside struct EvaluationVisitor { ... } — visitTset.

    std::string qubit_suffix(ExtendedDiracParser::LabeledContext *ctx) {
        if (ctx->qubitName() == nullptr) return {};
        const std::string name = ctx->qubitName()->getText();
        if (!AUTOQ::is_register_name(name))
            THROW_AUTOQ_ERROR("Invalid qubit name \"" + name + "\".");
        return name;
    }

    // Power expansion stamps the factor's qubit name onto every copy: "{S}^3 p" -> "{S} p ⊗ {S} p ⊗ {S} p".
    std::any visitLabeled(ExtendedDiracParser::LabeledContext *ctx) override {
        if (mode != EXPAND_POWER_AND_DIRACS_AND_REWRITE_COMPLEMENT)
            THROW_AUTOQ_ERROR("Qubit names are resolved during expansion.");
        const std::string body = std::any_cast<std::string>(visit(ctx->scset()));
        const std::string name = qubit_suffix(ctx);
        const std::string once = name.empty() ? body : body + " " + name;
        if (ctx->POWER() == nullptr) return once;
        int times = std::stoi(ctx->N->getText());
        std::string result;
        while (times-- > 0) {
            if (!result.empty()) result += " ⊗ ";
            result += once;
        }
        return result;
    }

    /* -------- VisitTset: tensor product (tset → labeled | tset ⊗ tset) -------- */
    std::any visitTset(ExtendedDiracParser::TsetContext *ctx) override {
        ExtendedDiracParser::ScsetContext *factor = ctx->labeled() == nullptr ? nullptr : ctx->labeled()->scset();
        if (mode == EXPAND_POWER_AND_DIRACS_AND_REWRITE_COMPLEMENT) {
            if (ctx->labeled() != nullptr) return visit(ctx->labeled());
            if (ctx->MUL() != nullptr || ctx->PROD() != nullptr)
                return std::any_cast<std::string>(visit(ctx->tset(0))) + " ⊗ " + std::any_cast<std::string>(visit(ctx->tset(1)));
            THROW_AUTOQ_ERROR("Undefined grammar for tset!");
        }
        if (ctx->labeled() != nullptr && (ctx->labeled()->POWER() != nullptr || ctx->labeled()->qubitName() != nullptr))
            THROW_AUTOQ_ERROR("Qubit names and powers should have been resolved before this phase.");
        if (mode == SPLIT_TENSORED_EXPRESSION_INTO_VECTOR_OF_SETS_WITHOUT_TENSOR) {
            if (factor != nullptr) {
                std::vector<std::string> result;
                result.push_back(factor->getText());
                return result;
            }
            if (ctx->MUL() != nullptr || ctx->PROD() != nullptr) {
                auto vec0 = std::any_cast<std::vector<std::string>>(visit(ctx->tset(0)));
                auto vec1 = std::any_cast<std::vector<std::string>>(visit(ctx->tset(1)));
                vec0.insert(vec0.end(), vec1.begin(), vec1.end());
                return vec0;
            }
            THROW_AUTOQ_ERROR("Undefined grammar for tset!");
        } else if (mode == COLLECT_KETS_AND_COMPUTE_UNIT_DECOMPOSITION_INDICES) {
            if (factor != nullptr) {
                segment2strs_t segment2strs;
                segment2strs.push_back(std::any_cast<strs2split_t>(visit(factor)));
                return segment2strs;
            } else if (ctx->MUL() != nullptr || ctx->PROD() != nullptr) {
                auto vec0 = std::any_cast<segment2strs_t>(visit(ctx->tset(0)));
                auto vec1 = std::any_cast<segment2strs_t>(visit(ctx->tset(1)));
                vec0.insert(vec0.end(), vec1.begin(), vec1.end());
                return vec0;
            } else {
                THROW_AUTOQ_ERROR("Undefined grammar for tset!");
            }
        } else if (mode == REWRITE_BY_UNIT_INDICES_AND_MAKE_ALL_VARS_DISTINCT) {
            if (factor != nullptr) {
                currentSplit = segment2split.front();
                segment2split.erase(segment2split.begin());
                return std::any_cast<std::string>(visit(factor));
            } else if (ctx->MUL() != nullptr || ctx->PROD() != nullptr) {
                std::string str0 = std::any_cast<std::string>(visit(ctx->tset(0)));
                std::string str1 = std::any_cast<std::string>(visit(ctx->tset(1)));
                return str0 + " ⊗ " + str1;
            } else {
                THROW_AUTOQ_ERROR("Undefined grammar for tset!");
            }
        } else if (mode == COMPUTE_CONNECTED_UNITS_INTO_A_GROUP_RELATION) {
            if (factor != nullptr) {
                segment2perm_t result;
                result.push_back(sortedConnectedComponent(std::any_cast<graph_t>(visit(factor))));
                return result;
            }
            if (ctx->MUL() != nullptr || ctx->PROD() != nullptr) {
                auto vec0 = std::any_cast<segment2perm_t>(visit(ctx->tset(0)));
                auto vec1 = std::any_cast<segment2perm_t>(visit(ctx->tset(1)));
                vec0.insert(vec0.end(), vec1.begin(), vec1.end());
                return vec0;
            }
            THROW_AUTOQ_ERROR("Undefined grammar for tset!");
        } else if (mode == REORDER_UNITS_BY_THE_GROUP) {
            if (factor != nullptr) {
                currentPerm = segment2perm.front();
                segment2perm.erase(segment2perm.begin());
                return std::any_cast<std::string>(visit(factor));
            }
            if (ctx->MUL() != nullptr || ctx->PROD() != nullptr) {
                std::string str0 = std::any_cast<std::string>(visit(ctx->tset(0)));
                std::string str1 = std::any_cast<std::string>(visit(ctx->tset(1)));
                return str0 + " ⊗ " + str1;
            }
            THROW_AUTOQ_ERROR("Undefined grammar for tset!");
        } else if (mode == EVALUATE_EACH_SET_BRACES_TO_LSTA) {
            if (factor != nullptr) {
                currentPerm = segment2perm.front();
                segment2perm.erase(segment2perm.begin());
                return std::any_cast<std::vector<AUTOQ::Automata<Symbol>>>(visit(factor));
            }
            if (ctx->MUL() != nullptr || ctx->PROD() != nullptr) {
                auto autVec0 = std::any_cast<std::vector<AUTOQ::Automata<Symbol>>>(visit(ctx->tset(0)));
                auto autVec1 = std::any_cast<std::vector<AUTOQ::Automata<Symbol>>>(visit(ctx->tset(1)));
                if (autVec0.size() != 1 || autVec1.size() != 1) {
                    THROW_AUTOQ_ERROR("We expect only one automaton in each vector here!");
                }
                return std::vector<AUTOQ::Automata<Symbol>>({autVec0.at(0) * autVec1.at(0)});
            }
            THROW_AUTOQ_ERROR("Undefined grammar for tset!");
        } else if (mode == SET_BRACES_IS_TENSOR_DECOMPOSED_INTO_GROUPS) {
            if (factor == nullptr) {
                THROW_AUTOQ_ERROR("We only decompose {diracs (: varcons)?}");
            }
            return std::any_cast<std::string>(visit(factor));
        } else if (mode == SHUFFLE_UNITS_IN_A_GROUP_WRT_QUBITS_AND_CONSTRUCT_LSTA_FINALLY) {
            if (factor != nullptr) {
                auto aut = std::any_cast<AUTOQ::Automata<AUTOQ::Symbol::Constrained>>(visit(factor));
                return aut;
            }
            if (ctx->MUL() != nullptr || ctx->PROD() != nullptr) {
                auto aut0 = std::any_cast<AUTOQ::Automata<AUTOQ::Symbol::Constrained>>(visit(ctx->tset(0)));
                auto aut1 = std::any_cast<AUTOQ::Automata<AUTOQ::Symbol::Constrained>>(visit(ctx->tset(1)));
                return aut0 * aut1;
            }
            THROW_AUTOQ_ERROR("Undefined grammar for tset!");
        } else {
            THROW_AUTOQ_ERROR("Unsupported mode!");
        }
    }
