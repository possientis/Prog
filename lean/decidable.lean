namespace hidden

class inductive decidable (p : Prop) : Type
  | is_false : ¬p → decidable p
  | is_true : p → decidable p

-- if-then-else
-- Pattern matching replaces direct recursor applications for code generation.
def ite (p : Prop) [d : decidable p] {α : Type} (t e : α) : α :=
  match d with
  | .is_false _ => e
  | .is_true _ => t

-- dependent version
def dite (p : Prop) [d : decidable p] {α : Type} (t : p → α) (e : ¬p → α) : α :=
  match d with
  | .is_false h => e h
  | .is_true h => t h

end hidden

--#check @instDecidableAnd
--#check @instDecidableOr
--#check @instDecidableNot
--#synth Decidable (True → False)

def step (a b x : Nat) : Nat :=
  if x < a ∨ x > b then 0 else 1

set_option pp.explicit true
--#print step

-- Every proposition is decidable; priority 0 keeps this a last resort.
attribute [local instance 0] Classical.propDecidable

def as_true2 (c : Prop) [Decidable c] : Prop :=
  if c then True else False

-- Use the local as_true2 definition rather than the old library as_true.
theorem of_as_true2 {c : Prop} [H1 : Decidable c] (H2 : as_true2 c) : c :=
  match H1, H2 with
  | isTrue H, _ => H
  | isFalse _, H2 => False.elim H2

notation "dec_trivial2" => of_as_true2 (by trivial)

example : 0 ≠ 1 ∧ (5 < 2 ∨ 3 < 7) := dec_trivial2
