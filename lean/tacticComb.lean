import Lean

-- Lean 4: `by` replaces `begin ... end`, and `<;>` applies a tactic
-- to every generated goal (Lean 3's sequencing `;`).
theorem L1 : ∀ (p q : Prop), p → p ∨ q := by
  intro p q H
  left
  assumption

--#check L1

theorem L2 : ∀ (p q : Prop), p → p ∨ q :=
  fun p q (H : p) => by { left; assumption }

--#check L2

theorem L3 : ∀ (p q : Prop), p → q → p ∧ q :=
  fun p q Hp Hq => by { constructor <;> assumption }

--#check L3

-- `first` tries alternatives with backtracking, replacing tactic `<|>`.
-- Each parenthesized alternative is a sequence, so a failed assumption
-- also rolls back its preceding left/right choice.
theorem L4 : ∀ (p q : Prop), p → p ∨ q :=
  fun p q Hp => by first | (left; assumption) | (right; assumption)

--#check L4

theorem L5 : ∀ (p q : Prop), q → p ∨ q :=
  fun p q Hq => by first | (left; assumption) | (right; assumption)

--#check L5

theorem L6 : ∀ (p q r : Prop), p → p ∨ q ∨ r :=
  fun p q r H => by repeat first | (left; assumption) | right | assumption

--#check L6

theorem L7 : ∀ (p q r : Prop), q → p ∨ q ∨ r :=
  fun p q r H => by repeat first | (left; assumption) | right | assumption

--#check L7

theorem L8 : ∀ (p q r : Prop), r → p ∨ q ∨ r :=
  fun p q r H => by repeat first | (left; assumption) | right | assumption

--#check L8

-- Lean 3's `meta def my_tac : tactic unit` and tactic quotation become
-- a named Lean 4 tactic elaborator. Its body still runs quoted tactics.
elab "my_tac" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    repeat first | (left; assumption) | right | assumption))

-- `#check my_tac` was term inspection in Lean 3. Here my_tac is tactic
-- syntax, not a term; the three proofs below check its elaboration.

theorem L9 : ∀ (p q r : Prop), p → p ∨ q ∨ r :=
  fun p q r H => by my_tac

--#check L9

theorem L10 : ∀ (p q r : Prop), q → p ∨ q ∨ r :=
  fun p q r H => by my_tac

--#check L10

theorem L11 : ∀ (p q r : Prop), r → p ∨ q ∨ r :=
  fun p q r H => by my_tac

--#check L11

theorem L12 : ∀ (p q r : Prop), p → q → r → p ∧ q ∧ r :=
  fun p q r Hp Hq Hr => by
    constructor <;> (try constructor) <;> assumption

--#check L12

theorem L13 : ∀ (p q r : Prop), p → q → r → p ∧ q ∧ r :=
  fun p q r Hp Hq Hr => by
    constructor
    all_goals try constructor
    all_goals assumption

--#check L13

theorem L14 : ∀ (p q r : Prop), p → q → r → p ∧ q ∧ r :=
  fun p q r Hp Hq Hr => by
    constructor
    any_goals constructor
    any_goals assumption

--#check L14

theorem L15 : ∀ (p q r : Prop), p → q → r → p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) :=
  fun p q r Hp Hq Hr => by
    repeat any_goals constructor
    all_goals assumption

--#check L15

theorem L16 : ∀ (p q r : Prop), p → q → r → p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) :=
  fun p q r Hp Hq Hr => by
    repeat any_goals first | constructor | assumption

--#check L16
