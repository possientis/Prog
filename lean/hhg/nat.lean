inductive nat2 : Type
  | zero : nat2
  | succ : nat2 → nat2

--#print nat2

inductive aexp : Type
  | num : Nat → aexp -- TODO: need Z
  | var : String → aexp
  | add : aexp → aexp → aexp
  | sub : aexp → aexp → aexp
  | mul : aexp → aexp → aexp
  | div : aexp → aexp → aexp

theorem add_zero2 : ∀ (n : Nat), 0 + n = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n IH => simp only [Nat.add_succ, IH]
