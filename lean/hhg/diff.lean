theorem L0 : "x" ≠ "y" := by
  decide -- Lean 4 replaces dec_trivial with decide for this decidable goal.
