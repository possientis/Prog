universe u

class setoid2 (α : Sort u) : Sort (max 1 u) where
  r : α → α → Prop
  iseqv : Equivalence r

--#check @Setoid
--#check @setoid2
-- Lean 4 Equivalence has named fields, rather than nested conjunctions:
--#check @Equivalence.refl
--#check @Quot

def quotient2 {α : Sort u} (s : Setoid α) := @Quot α s.r
--#check @Quotient
--#check @quotient2
--#check @Quotient.mk
--#check @Quotient.ind
--#check @Quotient.lift   -- ≈ is \~~ or \approx
--#check @Quotient.sound  -- ⟦ is \[[ , ⟧ is \]]
--#check @Quotient.exact

def eqv {α : Type u} (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv

theorem eqv_refl : ∀ {α : Type u} {p : α × α}, p ~ p := by
  intro α p
  exact Or.inl ⟨rfl, rfl⟩

theorem eqv_symm : ∀ {α : Type u} {p q : α × α}, p ~ q → q ~ p := by
  intro α p q H
  cases H with
  | inl H => exact Or.inl ⟨H.1.symm, H.2.symm⟩
  | inr H => exact Or.inr ⟨H.2.symm, H.1.symm⟩

theorem eqv_trans : ∀ {α : Type u} {p q r : α × α}, p ~ q → q ~ r → p ~ r := by
  intro α p q r H1 H2
  cases H1 with
  | inl H1 =>
    cases H2 with
    | inl H2 => exact Or.inl ⟨H1.1.trans H2.1, H1.2.trans H2.2⟩
    | inr H2 => exact Or.inr ⟨H1.1.trans H2.1, H1.2.trans H2.2⟩
  | inr H1 =>
    cases H2 with
    | inl H2 => exact Or.inr ⟨H1.1.trans H2.2, H1.2.trans H2.1⟩
    | inr H2 => exact Or.inl ⟨H1.1.trans H2.2, H1.2.trans H2.1⟩

theorem eqv_equivalence : ∀ {α : Type u}, Equivalence (@eqv α) := by
  intro α
  exact ⟨fun _ => eqv_refl, eqv_symm, eqv_trans⟩

instance uprod.setoid (α : Type u) : Setoid (α × α) :=
  Setoid.mk (@eqv α) eqv_equivalence

-- Set of unordered pairs defined as a quotient set.
def uprod (α : Type u) : Type u := Quotient (uprod.setoid α)
-- Core Lean 4 uses the explicit quotient constructor here.
def uprod.mk {α : Type u} (x y : α) : uprod α := Quotient.mk _ (x,y)
notation "{" x "," y "}" => uprod.mk x y

theorem L1 : ∀ {α : Type u} (x y : α), { x , y } = { y , x } := by
  intro α x y
  apply Quotient.sound
  exact Or.inr ⟨rfl, rfl⟩

private def mem_fn {α : Type u} (x : α) (p : α × α) : Prop :=
  match p with
  | (x₁,x₂) => x = x₁ ∨ x = x₂

private theorem mem_swap : ∀ {α : Type u} (x : α) (p : α × α),
  mem_fn x p = mem_fn x (p.2,p.1) := by
  intro α x p
  apply propext
  constructor <;> intro H
  · cases H with
    | inl H => exact Or.inr H
    | inr H => exact Or.inl H
  · cases H with
    | inl H => exact Or.inr H
    | inr H => exact Or.inl H

private theorem mem_respect : ∀ {α : Type u} (p₁ p₂ : α × α) (x : α),
  p₁ ≈ p₂ → mem_fn x p₁ = mem_fn x p₂ := by
  intro α p₁ p₂ x H
  change eqv p₁ p₂ at H
  cases p₁ with
  | mk x₁ y₁ =>
    cases p₂ with
    | mk x₂ y₂ =>
      cases H with
      | inl H =>
        obtain ⟨H1, H2⟩ := H
        dsimp at H1 H2
        simp [mem_fn, H1, H2]
      | inr H =>
        obtain ⟨H1, H2⟩ := H
        dsimp at H1 H2
        rw [← H1, ← H2]
        exact mem_swap x (x₁,y₁)
