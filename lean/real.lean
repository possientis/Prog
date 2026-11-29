import Init.Grind.Ordered.Ring

-- The type `real` remains abstract: these are assumptions about log and exp,
-- not floating-point implementations. Lean's bundled ring and order classes
-- replace the old library's `ordered_ring`, without any external dependency.
section
-- Retain the original shared ordered-ring/log/exp assumptions for all three
-- teaching lemmas, even when an individual proof only needs some of them.
set_option linter.unusedSectionVars false
variable (real : Type) [Lean.Grind.Ring real]
variable [LE real] [LT real] [Std.LawfulOrderLT real]
variable [Std.IsPartialOrder real] [Lean.Grind.OrderedRing real]
variable (log exp : real → real)
variable (log_exp_eq : ∀ x, log (exp x) = x)
variable (exp_log_eq : ∀ {x}, x > 0 → exp (log x) = x)
variable (exp_pos : ∀ x, exp x > 0)
variable (exp_add : ∀ x y, exp (x + y) = exp x * exp y)

-- This ensures the assumptions are available in tactic proofs.
include log_exp_eq exp_log_eq exp_pos exp_add

theorem L1 : ∀ (x y z : real), exp (x + y + z) = exp x * exp y * exp z :=
  fun x y z => calc
    exp (x + y + z) = exp (x + y) * exp z := by rw [exp_add]
    _ = exp x * exp y * exp z := by rw [exp_add]

--#check L1

theorem L2 : ∀ (x : real), x > 0 → exp (log x) = x :=
  fun x (H : x > 0) => show exp (log x) = x from exp_log_eq H

--#check L2

theorem L3 : ∀ (x y : real), x > 0 → y > 0 → log (x * y) = log x + log y :=
  fun x y Hx Hy => calc
    log (x * y) = log (exp (log x) * y) := by rw [exp_log_eq Hx]
    _ = log (exp (log x) * exp (log y)) := by rw [exp_log_eq Hy]
    _ = log (exp (log x + log y)) := by rw [exp_add]
    _ = log x + log y := by rw [log_exp_eq]

--#check L3
end

--#check @Int.sub_self

theorem L4 : ∀ (x : Int), x * 0 = 0 :=
  fun x => calc
    x * 0 = x * (1 - 1) := by rw [Int.sub_self]
    _ = x * 1 - x * 1 := by rw [Int.mul_sub]
    _ = 0 := by rw [Int.sub_self]

--#check L4
