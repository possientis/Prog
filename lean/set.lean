universe u

-- Type of subsets of α. A subset of α is a predicate over α.
def set2 (α : Type u) : Type u := α → Prop

-- Lean's default imports do not provide predicate sets. This minimal
-- standalone counterpart retains the original comparison with `set2`.
def set (α : Type u) : Type u := α → Prop
--#check @set2
-- Qualify the name to avoid the state-monad `set` operation.
--#check @_root_.set

variable (α : Type u)

def elem (x : α) (a : set α) := a x
instance : Membership α (set α) := ⟨fun a x => elem α x a⟩

theorem setext : ∀ {a b : set α}, (∀ (x : α), x ∈ a ↔ x ∈ b) → a = b := by
  intro a b H
  apply funext
  intro x
  exact propext (H x)

def empty2 : set α := fun _ => False
--#check @empty2
-- Lean 4 exposes the empty collection through its typeclass projection.
--#check @EmptyCollection.emptyCollection

-- Minimal empty-set notation for the standalone predicate-set examples.
instance : EmptyCollection (set α) := ⟨empty2 α⟩

def inter (a b : set α) : set α := fun x => x ∈ a ∧ x ∈ b
instance : Inter (set α) := ⟨inter α⟩

theorem inter_self : ∀ (a : set α), a ∩ a = a := by
  intro a
  apply funext
  intro x
  apply propext
  constructor
  · intro H
    exact H.1
  · intro H
    exact ⟨H, H⟩

theorem inter_empty : ∀ (a : set α), a ∩ ∅ = ∅ := by
  intro a
  apply funext
  intro x
  apply propext
  constructor
  · intro H
    exact H.2
  · intro H
    exact ⟨False.elim H, H⟩

theorem empty_lemma : ∀ (a : set α), ∅ ∩ a = ∅ := by
  intro a
  apply funext
  intro x
  apply propext
  constructor
  · intro H
    exact H.1
  · intro H
    exact ⟨H, False.elim H⟩

theorem inter_comm : ∀ (a b : set α), a ∩ b = b ∩ a := by
  intro a b
  apply funext
  intro x
  apply propext
  constructor <;> intro H <;> exact ⟨H.2, H.1⟩
