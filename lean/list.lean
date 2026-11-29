namespace hidden1
universe u

-- Deliberate abstract list interface: Lean 3 `constant` is Lean 4 `axiom`.
axiom list : Type u → Type u
axiom cons   : ∀ α : Type u, α → list α → list α
axiom nil    : ∀ α : Type u, list α
axiom head   : ∀ α : Type u, list α → α
axiom tail   : ∀ α : Type u, list α → list α
axiom append : ∀ α : Type u, list α → list α → list α
end hidden1

open List
open Nat
--#check [1,2,3,4,5]

theorem L1 : ∀ (p : Nat → Prop), p 0 → (∀ n, p (succ n)) → ∀ n, p n :=
  fun p H0 H1 n => by
    cases n with
    | zero => exact H0
    | succ n => exact H1 n
--#check L1

theorem L2 : ∀ (n : Nat), n ≠ 0 → succ (pred n) = n :=
  fun n H => by
    cases n with
    | zero => exact absurd rfl H
    | succ n => rfl
--#check L2

def f (n : Nat) : Nat := by
  cases n with
  | zero => exact 3
  | succ n => exact 7
--#check f

universe u

def tuple (α : Type u) (n : Nat) :=
  { l : List α // List.length l = n }

variable {α : Type u} {n : Nat}

def g {n : Nat} (_t : tuple α n) : Nat := by
  cases n
  · exact 3
  · exact 7

def my_tuple : tuple Nat 3 := ⟨[0,1,2], rfl⟩
example : g my_tuple = 7 := rfl
