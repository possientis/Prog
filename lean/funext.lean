universe u v

axiom funext2 : ∀ {α : Sort u} {β : α → Sort v} {f g : ∀ (x:α), β x},
  (∀ (x:α), f x = g x) → f = g

--#check @funext2
--#check @funext


theorem L1 : Prop = Sort 0 := rfl
theorem L2 : Type u = Sort (u + 1) := rfl


def f₁ (x : Nat) := x
def f₂ (x : Nat) := 0 + x

theorem feq : f₁ = f₂ :=
by
  apply funext
  intro x
  apply Eq.symm
  apply Nat.zero_add

def val1 : Nat := Eq.recOn (motive := fun _ _ => Nat) feq (0 : Nat)

-- #check @ Eq.recOn

-- complicated !
-- #reduce val1

-- evaluates to 0
-- #eval val1

theorem tteq : (True ∧ True) = True :=
by
  apply propext
  constructor
  · intro H
    cases H with
    | intro H1 H2 => assumption
  · intro H
    constructor <;> assumption

def val2 : Nat := Eq.recOn (motive := fun _ _ => Nat) tteq 0

-- complicated !
-- #reduce val2

-- evaluates to 0
-- #eval val2
