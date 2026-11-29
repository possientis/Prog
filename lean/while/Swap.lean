import Stmt
import Subst
import Hoare

def Swap : Stmt :=
  "t" :== x ;;
  "x" :== y ;;
  "y" :== aVar "t"

def p₁ (n m : Nat) : Pred := fun s => s "x" = n ∧ s "y" = m

def p₂ (n m : Nat) : Pred := fun s => s "x" = m ∧ s "y" = n

def p₃ (n m : Nat) : Pred := fun s => s "t" = n ∧ s "y" = m

def p₄ (n m : Nat) : Pred := fun s => s "x" = m ∧ s "t" = n

theorem L0 : ("y" = "t") = False := by
  apply propext
  constructor
  · intro h; exact (by decide : "y" ≠ "t") h
  · intro h; exact False.elim h

theorem L1 : ∀ (n m : Nat), subst "t" x (p₃ n m) = p₁ n m := by
  intro n m
  funext s
  apply propext
  simp [subst, bindVar, p₁, p₃, x, aVar]

theorem L2 : ∀ (n m : Nat), subst "x" y (p₄ n m) = p₃ n m := by
  intro n m
  funext s
  apply propext
  simp [subst, bindVar, p₃, p₄, y, aVar, and_comm]

theorem L3 : ∀ (n m : Nat), subst "y" (aVar "t") (p₂ n m) = p₄ n m := by
  intro n m
  funext s
  apply propext
  simp [subst, bindVar, p₂, p₄, aVar]

theorem Swap_Correct : ∀ (n m : Nat), Hoare (p₁ n m) Swap (p₂ n m) := by
  intro n m
  unfold Swap
  apply seq_intro _ (p₃ n m)
  · rw [← L1]; apply assign_intro
  · apply seq_intro _ (p₄ n m)
    · rw [← L2]; apply assign_intro
    · rw [← L3]; apply assign_intro
