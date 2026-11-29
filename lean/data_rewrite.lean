import Init.Grind.Ring.Basic

universe u

example {α : Type u} [Lean.Grind.Ring α] (a b c : α) :
  a * 0 + 0 * b + c * 0 + 0 * a = 0 :=
  by
    rw [Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.mul_zero,
        Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul]
    repeat rw [Lean.Grind.Semiring.add_zero]

-- Keep this proof as a def, as in the original data-rewriting example.
set_option linter.defProp false in
def ex2 {α : Type u} [Lean.Grind.Ring α] (a b c : α) :
  a * 0 + 0 * b + c * 0 + 0 * a = 0 :=
  by
    rw [Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.mul_zero,
        Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul]
    repeat rw [Lean.Grind.Semiring.add_zero]

-- #check @ex2
