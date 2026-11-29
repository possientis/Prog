-- Keep the intentionally unused hypothesis in this introductory example.
set_option linter.unusedVariables false in
theorem L1 (a b : Prop) (Ha : a) (Hb : b) : a := by apply Ha

set_option pp.beta true -- aggressive beta reduction
set_option trace.Meta.Tactic.simp.rewrite true
