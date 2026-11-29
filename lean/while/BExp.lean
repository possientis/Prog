import Env
import AExp

-- Shallow embedding for boolean expressions.
def BExp : Type := Env → Prop

-- A variable is read iff rebinding it can change the proposition.
def BRead (b : BExp) : set String :=
  fun x => ∃ (s : Env) (n : Nat), b (bindVar x (aNum n) s) ≠ b s
