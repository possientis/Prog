-- Lean 4 uses `by` for tactic blocks and `fun ... =>` for `assume`.
-- `constructor` replaces the old conjunction/iff `split`; `<;>` is
-- Lean 3's goal-distributing semicolon, while `;` just sequences tactics.
theorem L1 : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
  fun p q hp hq => by
    apply And.intro
    · exact hp
    · apply And.intro
      · exact hq
      · exact hp

--#check L1
--#print L1

theorem L2 : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
  fun p q hp hq => by
    apply And.intro hp
    exact And.intro hq hp

--#print L2

theorem L3 : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
  fun p q hp hq => by
    apply And.intro hp;     -- sequencing with a semicolon is fine too
    exact And.intro hq hp

theorem L4 : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
  fun p q hp hq => by exact And.intro hp (And.intro hq hp)

section
variable {p q : Prop} (hp : p) (hq : q)
include hp hq    -- bring those into context needed for proof

example : p ∧ q ∧ p := by
  apply And.intro hp
  exact And.intro hq hp

omit hp hq      -- cancels previous 'include' directive
end

theorem L5 : ∀ (p q r : Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  fun p q r => by
    constructor
    · intro H
      cases And.right H with
      | inl Hq =>
        left
        constructor
        · exact And.left H
        · assumption
      | inr Hr =>
        right
        constructor
        · exact And.left H
        · assumption
    · intro H
      cases H with
      | inl H' =>
        constructor
        · exact And.left H'
        · left
          exact And.right H'
      | inr H' =>
        constructor
        · exact And.left H'
        · right
          cases H' with
          | intro Hp Hr => assumption
          -- Lean 4 `cases` introduces fields directly; no extra `intros`.

--#check L5

-- Lean 4 reserves `theorem` for propositions; this data-valued example
-- must be a `def`, with exactly the same name, type, and tactic body.
def L6 : ∀ (α : Type), α → α := by
  intro α
  intro x
  exact x

--#check L6

theorem L7 : ∀ (α : Type) (x : α), x = x := by
  intro α x
  exact Eq.refl x

--#check L7

theorem L8 : ∀ (m n p : Nat), m = n → m = p → p = n := by
  intro n m p H1 H2
  apply Eq.trans
  · apply Eq.symm
    assumption
  · assumption

--#check L8

theorem L9 : ∀ (m n p q : Nat), m = n → n = p → p = q → m = q := by
  intro m n p q H1 H2 H3
  apply Eq.trans
  · assumption
  · apply Eq.trans <;> assumption

--#check L9

-- The deliberately unused binders belong to this constant-function lesson.
set_option linter.unusedVariables false in
theorem L10 : ∀ (n : Nat), (fun x : Nat => 0) 0 = 0 := by
  intro n
  rfl

--#check L10

theorem L11 : ∀ (m n p : Nat), m = n → m = p → p = n := by
  intro n m p H1 H2
  -- Core Lean 4 lacks the old relation-generic `transitivity` tactic;
  -- applying Eq.trans and Eq.symm makes the same intermediate goals.
  apply Eq.trans
  · apply Eq.symm; assumption
  · assumption

--#check L11

theorem L12 : ∀ (n : Nat), n ≤ n := by
  intro n
  -- `rfl` only proves equality in core Lean 4, unlike Lean 3's
  -- reflexivity tactic for registered reflexive relations.
  exact Nat.le_refl n

--#check L12

theorem L13 : ∃ (n : Nat), 5 = n := by
  apply Exists.intro
  rfl

--#check L13

theorem L14 : ∃ (n : Nat), 5 = n := by
  -- Core Lean 4 lacks `fapply`. Explicit holes preserve its lesson:
  -- expose the witness goal before the proof goal, unlike `apply` above.
  refine Exists.intro ?_ ?_
  · exact 5
  · rfl

--#check L14

theorem L15 : 3 = 3 := by
  generalize 3 = x
  revert x
  intro y
  rfl

theorem L16 : 2 + 3 = 5 := by
  generalize H : 3 = x
  rw [← H]

--#check L15

theorem L17 : ∀ (p q : Prop), p ∨ q → q ∨ p := by
  intro p q H
  cases H with
  | inl Hp => right; assumption
  | inr Hq => left; assumption

theorem L18 : ∀ (p q : Prop), p ∧ q → q ∧ p := by
  intro p q H
  cases H with
  | intro Hp Hq => constructor <;> assumption

theorem L19 : ∀ (p q r : Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  intro p q r
  constructor <;> intro H
  · cases H with
    | intro Hp Hqr =>
      cases Hqr with
      | inl Hq => left; constructor <;> assumption
      | inr Hr => right; constructor <;> assumption
  · cases H with
    | inl H =>
      cases H with
      | intro Hp Hq =>
        constructor
        · assumption
        · left; assumption
    | inr H =>
      cases H with
      | intro Hp Hr =>
        constructor
        · assumption
        · right; assumption

--#check L19

theorem L20 : ∀ (p q : Nat → Prop), (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro p q H
  cases H with
  | intro x H =>
    constructor
    left
    assumption

theorem L21 : ∀ (p q : Nat → Prop), (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro p q H
  cases H with
  | intro x H => exists x; left; assumption -- `exists` replaces `existsi`.

--#check L21

universe u v

-- writing function body with tactics
def swap_pair {α : Type u} {β : Type v} : α × β → β × α := by
  intro x
  cases x with
  | mk x y => constructor <;> assumption

--#check @swap_pair

def swap_sum {α : Type u} {β : Type v} : α ⊕ β → β ⊕ α := by
  intro x
  cases x with
  | inl x => right; assumption
  | inr x => left; assumption

--#check @swap_sum

theorem L22 : ∀ (p q : Prop), p ∧ ¬p → q := by
  intro p q H
  cases H with
  | intro H1 H2 => contradiction

--#check L22

theorem L23 : ∀ (p q r : Prop), p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro p q r H
  exact
    have Hp : p := H.left
    have Hqr : q ∨ r := H.right
    show (p ∧ q) ∨ (p ∧ r) from by
      cases Hqr with
      | inl Hq => left; exact ⟨Hp, Hq⟩
      | inr Hr => right; exact ⟨Hp, Hr⟩

--#check L23

theorem L24 : ∀ (p q r : Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  intro p q r
  constructor <;> intro H
  · cases H.right with
    | inl Hq => left; exact ⟨H.left, Hq⟩
    | inr Hr => right; exact ⟨H.left, Hr⟩
  · cases H with
    | inl Hp =>
      constructor
      · exact Hp.left
      · left; exact Hp.right
    | inr Hq =>
      constructor
      · exact Hq.left
      · right; exact Hq.right

--#check L24

-- using show and from: tactic `show` changes the target, while
-- `exact (show ... from ...)` is the term-form replacement for old `from`.
theorem L25 : ∀ (p q r : Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  intro p q r
  constructor
  · show p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r)
    intro H
    show (p ∧ q) ∨ (p ∧ r)
    cases H with
    | intro Hp Hqr =>
      cases Hqr with
      | inl Hq => left; exact (show p ∧ q from ⟨Hp, Hq⟩)
      | inr Hr => right; exact (show p ∧ r from ⟨Hp, Hr⟩)
  · show (p ∧ q) ∨ (p ∧ r) → p ∧ (q ∨ r)
    intro H
    show p ∧ (q ∨ r)
    cases H with
    | inl Hpq =>
      cases Hpq with
      | intro Hp Hq =>
        constructor
        · show p; assumption
        · show q ∨ r; left; assumption
    | inr Hpr =>
      cases Hpr with
      | intro Hp Hr =>
        constructor
        · show p; assumption
        · show q ∨ r; right; assumption

--#check L25

-- Old `show p` could select a later goal. Lean 4 `show` only changes
-- the current target, so `rotate_left` explicitly selects that goal first.
theorem L26 : ∀ (p q : Prop), p ∧ q → q ∧ p := by
  intro p q H
  cases H with
  | intro Hp Hq =>
    constructor
    rotate_left
    · show p; assumption
    · show q; assumption

theorem L27 : ∀ (p q : Prop), p ∧ q → q ∧ p := by
  intro p q H
  cases H with
  | intro Hp Hq =>
    constructor
    · show q; assumption
    · show p; assumption

--#check L26
--#check L27

-- using the have tactic; Lean 3's `have ..., from ...` becomes `:=`.
theorem L28 : ∀ (p q r : Prop), p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro p q r H
  cases H with
  | intro Hp Hqr =>
    cases Hqr with
    | inl Hq =>
      have Hpq : p ∧ q := ⟨Hp, Hq⟩
      left; assumption
    | inr Hr =>
      have Hpr : p ∧ r := ⟨Hp, Hr⟩
      right; assumption

--#check L28

-- 'have' is for proof what 'let' is for data
theorem L29 : ∀ (p q r : Prop), p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro p q r H
  cases H with
  | intro Hp Hqr =>
    cases Hqr with
    | inl Hq =>
      have Hpq : p ∧ q := ⟨Hp, Hq⟩
      left; assumption
    | inr Hr =>
      have Hpr : p ∧ r := ⟨Hp, Hr⟩
      right; assumption

--#check L29

theorem L30 : ∃ (n : Nat), n + 2 = 8 := by
  let n : Nat := 3 * 2
  -- `exists n` now also tries reflexivity and would close this goal.
  -- `refine` keeps the explicit reflexivity step of the old `existsi`.
  refine ⟨n, ?_⟩
  rfl

--#check L30

theorem L31 : ∀ (p q r : Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  intro p q r
  constructor
  · show p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r)
    -- An explicit proof lambda replaces `assume H : ...`.
    exact fun (H : p ∧ (q ∨ r)) => by
      cases H with
      | intro Hp Hqr =>
        show (p ∧ q) ∨ (p ∧ r)
        exact by
          cases Hqr with
          | inl Hq => left; exact (show p ∧ q from ⟨Hp, Hq⟩)
          | inr Hr => right; exact (show p ∧ r from ⟨Hp, Hr⟩)
  · show (p ∧ q) ∨ (p ∧ r) → p ∧ (q ∨ r)
    exact fun (H : (p ∧ q) ∨ (p ∧ r)) => by
      show p ∧ (q ∨ r)
      cases H with
      | inl Hpq =>
        exact by
          cases Hpq with
          | intro Hp Hq =>
            constructor
            · exact (show p from Hp)
            · show q ∨ r; left; exact Hq
      | inr Hpr =>
        exact by
          cases Hpr with
          | intro Hp Hr =>
            constructor
            · exact (show p from Hp)
            · show q ∨ r; right; exact Hr

--#check L31

-- Curly braces still delimit tactic sequences, now inside `by` rather
-- than replacing `begin ... end` directly. Bullets delimit branch goals.
theorem L32 : ∀ (p q r : Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  intro p q r
  constructor
  · show p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r)
    exact fun (H : p ∧ (q ∨ r)) => by
      cases H with
      | intro Hp Hqr =>
        show (p ∧ q) ∨ (p ∧ r)
        { cases Hqr with
          | inl Hq => left; exact (show p ∧ q from ⟨Hp, Hq⟩)
          | inr Hr => right; exact (show p ∧ r from ⟨Hp, Hr⟩) }
  · show (p ∧ q) ∨ (p ∧ r) → p ∧ (q ∨ r)
    exact fun (H : (p ∧ q) ∨ (p ∧ r)) => by
      show p ∧ (q ∨ r)
      cases H with
      | inl Hpq =>
        { cases Hpq with
          | intro Hp Hq =>
            constructor
            · exact (show p from Hp)
            · show q ∨ r; left; exact Hq }
      | inr Hpr =>
        { cases Hpr with
          | intro Hp Hr =>
            constructor
            · exact (show p from Hp)
            · show q ∨ r; right; exact Hr }

--#check L32

theorem L33 : ∀ (p q r : Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  intro p q r
  constructor
  · { exact fun (H : p ∧ (q ∨ r)) => by
        cases H with
        | intro Hp Hqr =>
          show (p ∧ q) ∨ (p ∧ r)
          cases Hqr with
          | inl Hq => { left; exact (show p ∧ q from ⟨Hp, Hq⟩) }
          | inr Hr => { right; exact (show p ∧ r from ⟨Hp, Hr⟩) } }
  · { exact fun (H : (p ∧ q) ∨ (p ∧ r)) => by
        show p ∧ (q ∨ r)
        cases H with
        | inl Hpq =>
          { cases Hpq with
            | intro Hp Hq =>
              constructor
              · { exact (show p from Hp) }
              · { show q ∨ r; left; exact (show q from Hq) } }
        | inr Hpr =>
          { cases Hpr with
            | intro Hp Hr =>
              constructor
              · { exact (show p from Hp) }
              · { show q ∨ r; right; exact (show r from Hr) } } }

--#check L33
