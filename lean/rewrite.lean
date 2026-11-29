import Init.Grind.Ring.Basic


theorem L1 : ∀ (f : Nat → Nat) (k : Nat), f 0 = 0 → k = 0 → f k = 0 :=
  fun f k H1 H2 =>
    by
      rw [H2]
      rw [H1]

--#check L1

theorem L2 : ∀ (x y : Nat) (p : Nat → Prop) (q : Prop), (q → x = y) → p y → q → p x :=
  fun x y p q H1 H2 H3 =>
    by
      rw [H1 H3]
      assumption

--#check L2


theorem L3 : ∀ (f : Nat → Nat) (a b : Nat), a = b → f a = 0 → f b = 0 :=
  fun f a b H1 H2 =>
    by
      rw [←H1, H2]

theorem L4 : ∀ (a b c : Nat), a + b + c = a + c + b :=
  fun a b c => by rw [Nat.add_assoc, Nat.add_comm b, ←Nat.add_assoc]

--#check L4


theorem L5 : ∀ (a b c : Nat), a + b + c = a + c + b :=
  fun a b c =>
    by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm b]

--#check L5

theorem L6 : ∀ (a b c : Nat), a + b + c = a + c + b :=
  fun a b c =>
    by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm _ b]

--#check L6


theorem L7 : ∀ (f : Nat → Nat) (a : Nat), a + 0 = 0 → f a = f 0 :=
  fun f a H =>
    by
      rw [Nat.add_zero] at H
      rw [H]

-- rewrite can be used for Set, not just Prop

universe u

def tuple (α : Type u) (n : Nat) := { l : List α // List.length l = n}

--#print tuple


def ex1 {α : Type u} (n : Nat) (H:n = 0) (t:tuple α n) : tuple α 0 :=
  by
    rw [H] at t
    assumption

--#check @ex1

-- Keep this proof as a def, as in the original data-rewriting example.
set_option linter.defProp false in
def ex3 {α : Type u} [Lean.Grind.Ring α] (a b c : α) :
  a * 0 + 0 * b + c * 0 + 0 * a = 0 :=
  by
    rw [Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.mul_zero,
        Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul]
    repeat rw [Lean.Grind.Semiring.add_zero]

--#check @ex3
