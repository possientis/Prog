LEAN ?= lean
override BUILD_DIR := .build
export LEAN_PATH := $(abspath $(BUILD_DIR))$(if $(LEAN_PATH),:$(LEAN_PATH))

MODULES := Env AExp BExp Subst Stmt BigStep Reduce CloReduce BigStepEquiv Hoare HoareSyntax Soundness Swap ReducePar
TARGETS := $(addprefix $(BUILD_DIR)/,$(addsuffix .olean,$(MODULES)))

.PHONY: all test clean
all: $(TARGETS)
test: all

$(BUILD_DIR):
	mkdir -p "$@"

$(BUILD_DIR)/%.olean: %.lean | $(BUILD_DIR)
	$(LEAN) -o "$@" "$<"

$(BUILD_DIR)/AExp.olean: $(BUILD_DIR)/Env.olean
$(BUILD_DIR)/BExp.olean: $(BUILD_DIR)/Env.olean $(BUILD_DIR)/AExp.olean
$(BUILD_DIR)/Subst.olean: $(BUILD_DIR)/Env.olean $(BUILD_DIR)/AExp.olean
$(BUILD_DIR)/Stmt.olean: $(BUILD_DIR)/Env.olean $(BUILD_DIR)/AExp.olean $(BUILD_DIR)/BExp.olean
$(BUILD_DIR)/BigStep.olean: $(BUILD_DIR)/Stmt.olean
$(BUILD_DIR)/Reduce.olean: $(BUILD_DIR)/Stmt.olean
$(BUILD_DIR)/CloReduce.olean: $(BUILD_DIR)/Stmt.olean $(BUILD_DIR)/Reduce.olean
$(BUILD_DIR)/BigStepEquiv.olean: $(BUILD_DIR)/Stmt.olean $(BUILD_DIR)/BigStep.olean $(BUILD_DIR)/Reduce.olean $(BUILD_DIR)/CloReduce.olean
$(BUILD_DIR)/Hoare.olean: $(BUILD_DIR)/Stmt.olean $(BUILD_DIR)/Subst.olean $(BUILD_DIR)/BigStep.olean
$(BUILD_DIR)/HoareSyntax.olean: $(BUILD_DIR)/Stmt.olean $(BUILD_DIR)/Subst.olean
$(BUILD_DIR)/Soundness.olean: $(BUILD_DIR)/HoareSyntax.olean $(BUILD_DIR)/BigStep.olean
$(BUILD_DIR)/Swap.olean: $(BUILD_DIR)/Stmt.olean $(BUILD_DIR)/Subst.olean $(BUILD_DIR)/Hoare.olean
$(BUILD_DIR)/ReducePar.olean: $(BUILD_DIR)/Stmt.olean $(BUILD_DIR)/Reduce.olean

clean:
	@rm -rf -- "$(BUILD_DIR)"
