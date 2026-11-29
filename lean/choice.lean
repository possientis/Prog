universe u

class inductive nonempty2 (α : Sort u) : Prop
  | intro : α → nonempty2 α


--#check @Nonempty
--#check @nonempty2

theorem L1 : ∀ {α : Type u}, Nonempty α ↔ ∃ (_x : α), True := by
  intro α
  constructor
  · intro H
    cases H with
    | intro x => exact ⟨x, True.intro⟩
  · intro H
    cases H with
    | intro x _ => exact ⟨x⟩

axiom choice2 {α : Sort u} : Nonempty α → α

--#check @choice2
--open Classical
--#check @choice

-- This returns data, so Lean 4 requires a definition rather than a theorem.
noncomputable def indefinite_description2 {α : Sort u} (p : α → Prop) :
    (∃ x, p x) → {x // p x} := by
  intro H
  apply Classical.choice
  cases H with
  | intro x H => exact ⟨⟨x, H⟩⟩ /- now possible -/

noncomputable def some2 {α : Sort u} {p : α → Prop} (H : ∃ x, p x) : α :=
  Subtype.val (Classical.indefiniteDescription p H)

theorem some_spec {α : Sort u} {p : α → Prop} (H : ∃ x, p x) :
    p (Classical.choose H) :=
  Subtype.property (Classical.indefiniteDescription p H)


-- Inhabited is data too, not a proposition.
@[instance_reducible]
noncomputable def inhabited_of_nonempty {α : Type u} : Nonempty α → Inhabited α := by
  intro H
  apply Classical.choice
  cases H with
  | intro x => exact ⟨⟨x⟩⟩ /- now possible -/

--#check @Classical.strongIndefiniteDescription
--#check @Classical.epsilon
