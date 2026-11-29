import Init.Data.List.Lemmas
import Init.Grind.Ring.Basic
open List

theorem L1 : ∀ (x y z : Nat), (x + 0) * (0 + y * 1 + z * 0) = x * y :=
  fun x y z => by simp
--#check L1

theorem L2 : ∀ (x y z : Nat) (p : Nat → Prop), p (x * y) → p ((x + 0) * (0 + y * 1 + z * 0)) :=
  fun x y z p H => by simpa using H
--#check L2

/-
theorem L3 : ∀ (xs : List Nat), reverse (xs ++ [1,2,3]) = [3,2,1] ++ reverse xs :=
  fun xs => by simp
-/

-- Commutativity/associativity are local simp rules, as in the original.
-- Addition commutativity is explicit: modern simp does not use it by default.
attribute [local simp] Nat.mul_comm Nat.mul_assoc Nat.mul_left_comm Nat.add_comm

theorem L4 : ∀ (x y z w : Nat), x * y + z * w * x = x * w * z + y * x :=
  fun x y z w => by simp
--#check L4
--#check @Nat.mul_left_comm

theorem L5 : ∀ (x y z w : Nat) (p : Nat → Prop),
  p (x * y + z * w * x) → p (x * w * z + y * x) :=
    fun x y z w p H => by
      simp
      simp at H
      assumption
--#check L5

-- Core Lean supplies the full commutative-ring interface in Lean.Grind;
-- use it instead of the removed Lean 3 `comm_ring` (no Mathlib dependency).
variable {α : Type} [Lean.Grind.CommRing α]

theorem L6 : ∀ (x y z : α), (x - x) * y + z = z :=
  fun x y z => by
    simp [Lean.Grind.AddCommGroup.sub_self, Lean.Grind.Semiring.zero_mul,
      Lean.Grind.AddCommMonoid.zero_add]
--#check @L6

attribute [local simp] Lean.Grind.CommSemiring.mul_comm
  Lean.Grind.Semiring.mul_assoc Lean.Grind.CommSemiring.mul_left_comm
  Lean.Grind.Semiring.add_comm

theorem L7 : ∀ (x y z w : α), x * y + z * w * x = x * w * z + y * x :=
  fun x y z w => by simp
--#check @L7

def f (m n : Nat) : Nat := m + n + m

theorem L8 : ∀ {m n : Nat}, n = 1 → 0 = m → (f m n) * m = m :=
  fun {m n} _H1 H2 => by simp [f, H2.symm]
--#check @L8

theorem L9 : ∀ (f : Nat → Nat) (k : Nat), f 0 = 0 → k = 0 → f k = 0 :=
  fun f k H1 H2 => by simp [H2, H1]
--#check L9

theorem L10 : ∀ (f : Nat → Nat) (k : Nat), f 0 = 0 → k = 0 → f k = 0 :=
  fun f k H1 H2 => by simp_all
--#check L10

theorem L11 : ∀ (u w x y z : Nat), x = y + z → w = u + x → w = z + y + u :=
  fun u w x y z H1 H2 => by simp_all
--#check L11

theorem L12 : ∀ (p q : Prop), p → (p ∧ q ↔ q) :=
  fun p q Hp => by simp_all
--#check L12

theorem L13 : ∀ (p q : Prop), p → p ∨ q := fun p q H => by simp_all
--#check L13

theorem L14 : ∀ (p q r : Prop), p → q → p ∧ (q ∨ r) :=
  fun p q r Hp Hq => by simp_all
--#check L14

theorem L15 : ∀ (x x' y y' : Nat),
  x + 0 = x' → y + 0 = y' → x + y + 0 = x' + y' :=
    fun x x' y y' Hx Hy => by
      simp at Hx
      simp at Hy
      simp_all
--#check L15

theorem L16 : ∀ (x y z u w : Nat) (p : Nat → Prop),
  x = y + z →
  w = u + x →
  p (z + y + u) →
  p w := fun x y z u w p H1 H2 H3 => by
    simp at *
    simp_all [Nat.add_left_comm]
--#check L16

universe u

def mk_symm {α : Type} (xs : List α) : List α := xs ++ reverse xs
--#check @mk_symm

-- These remain separate commented exercises, sharing their original name.
/-
theorem L17 : ∀ (α : Type) (xs ys : List α), reverse (xs ++ ys) = reverse ys ++ reverse xs :=
  fun α xs ys => by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, List.append_assoc]
-/

/-
theorem L17 : ∀ (α : Type) (xs : List α), reverse (mk_symm xs) = mk_symm xs :=
  fun α xs => by
    unfold mk_symm
    simp
-/
