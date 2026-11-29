mutual
  inductive even : Nat → Prop
  | even_zero : even 0
  | even_succ : ∀ n, odd n → even (n + 1)
  inductive odd : Nat → Prop
  | odd_succ : ∀ n, even n → odd (n + 1)
end

open even odd

theorem not_odd_zero : ¬ odd 0 := by
  intro H
  cases H

mutual
  theorem even_of_odd_succ : ∀ (n : Nat), odd (n + 1) → even n
  | _, odd_succ _ ne => ne

  theorem odd_of_even_succ : ∀ (n : Nat), even (n + 1) → odd n
  | _, even_succ _ no => no
end

universe u

namespace hidden

mutual
  inductive tree (α : Type u) : Type u
  | node : α → list_tree α → tree α
  inductive list_tree (α : Type u) : Type u
  | nil : list_tree α
  | cons : tree α → list_tree α → list_tree α
end

open list_tree

--#check @nil

end hidden

-- nested inductive type, 'tree' appears inside the 'List' type constructor
inductive tree (α : Type u)
| mk : α → List (tree α) → tree α

-- mutually recursive definitions of functions
mutual
  def beven : Nat → Bool
  | 0     => true
  | n + 1 => bodd n
  def bodd : Nat → Bool
  | 0     => false
  | n + 1 => beven n
end

example (n : Nat) : beven (n + 1) = bodd n  := by simp [beven]
example (n : Nat) : bodd (n + 1) = beven n := by simp [bodd]

theorem even_eq_not_odd : ∀ (n : Nat), beven n = !(bodd n) := by
  intro n
  induction n with
  | zero => simp [bodd, beven]
  | succ n IH =>
    simp only [beven, bodd]
    rw [IH]
    simp

inductive Term
| Const : String → Term
| App   : String → List Term → Term

open Term

mutual
  def numConsts : Term → Nat
  | Const _  => 1
  | App _ ts => numConstsLst ts
  def numConstsLst : List Term → Nat
  | [] => 0
  | t :: ts => numConsts t + numConstsLst ts
end

def ex1 : Term := App "f" [App "g" [Const "x"], Const "y"]

--#eval numConsts ex1
