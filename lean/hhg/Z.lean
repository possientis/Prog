open Prod
open Nat

def equiv (p q : Nat × Nat) : Prop := fst p + snd q = fst q + snd p


theorem L₁ : ∀ (n m : Nat), succ n = succ m → n = m := by
  intro n m H₁
  cases H₁
  rfl

theorem L₂ : ∀ (n m p : Nat), n + p = m + p → n = m := by
  intro n m p
  revert n m
  induction p with
  | zero =>
    intro n m H₁
    exact H₁
  | succ p IH =>
    intro n m H₁
    apply IH
    have H₂ : succ (n + p) = succ (m + p) := H₁
    apply L₁
    exact H₂

theorem equiv_refl : ∀ (p : Nat × Nat), equiv p p := by
  unfold equiv
  intro p
  cases p with
  | mk n m => rfl

theorem equiv_sym : ∀ (p q : Nat × Nat), equiv p q → equiv q p := by
  unfold equiv
  intro p q
  cases p with
  | mk n m =>
    cases q with
    | mk n' m' =>
      intro H1
      exact H1.symm

theorem equiv_trans : ∀ (p q r : Nat × Nat), equiv p q → equiv q r → equiv p r := by
  intro p q r
  cases p with
  | mk n₁ m₁ =>
    cases q with
    | mk n₂ m₂ =>
      cases r with
      | mk n₃ m₃ =>
        unfold equiv
        intro H₁ H₂
        have H₃ : (n₁ + m₃) + m₂ = (m₁ + n₃) + m₂ := by
          calc
            n₁ + m₃ + m₂ = n₁ + (m₃ + m₂) := by apply Nat.add_assoc
            _ = n₁ + (m₂ + m₃) := by rw [Nat.add_comm m₃ m₂]
            _ = (n₁ + m₂) + m₃ := by rw [Nat.add_assoc]
            _ = (m₁ + n₂) + m₃ := by rw [H₁, Nat.add_comm n₂ m₁]
            _ = m₁ + (n₂ + m₃) := by apply Nat.add_assoc
            _ = m₁ + (m₂ + n₃) := by rw [H₂, Nat.add_comm n₃ m₂]
            _ = m₁ + (n₃ + m₂) := by rw [Nat.add_comm m₂ n₃]
            _ = m₁ + n₃ + m₂ := by rw [Nat.add_assoc]
        have H₄ : n₁ + m₃ = m₁ + n₃ := L₂ _ _ _ H₃
        simpa only [Nat.add_comm m₁ n₃] using H₄

theorem equiv_equiv : Equivalence equiv := by
  constructor
  · apply equiv_refl
  · apply equiv_sym
  · apply equiv_trans

-- A type together with an equivalence relation on it
@[instance_reducible, instance] def Z_setoid : Setoid (Nat × Nat) :=
  { r := equiv
    iseqv := equiv_equiv }

-- Just testing the builtin notation ≈ for setoid  \~~
theorem equiv_def : ∀ (x y : Nat × Nat), x ≈ y ↔ equiv x y := by
  intro x y
  constructor <;> intro H₁ <;> exact H₁

def Z : Type := Quotient Z_setoid

def Z.zero : Z := Quotient.mk Z_setoid (0, 0) -- quotient representative

theorem zero_eq : ∀ (n : Nat), Z.zero = Quotient.mk Z_setoid (n, n) := by
  intro n
  unfold Z.zero
  apply Quotient.sound
  rw [equiv_def]
  unfold equiv
  simp

def add_ (p q : Nat × Nat) : Z := by
  cases p with
  | mk n₁ m₁ =>
    cases q with
    | mk n₂ m₂ => exact Quotient.mk Z_setoid (n₁ + n₂, m₁ + m₂)

def Z.add : Z → Z → Z := Quotient.lift₂ (s₁ := Z_setoid) (s₂ := Z_setoid) add_ (by
  intro a₁ a₂ a₁' a₂'
  cases a₁ with
  | mk n₁ m₁ =>
    cases a₂ with
    | mk n₂ m₂ =>
      cases a₁' with
      | mk n₁' m₁' =>
        cases a₂' with
        | mk n₂' m₂' =>
          intro H₁ H₂
          unfold add_
          apply Quotient.sound
          rw [equiv_def]
          unfold equiv
          rw [equiv_def] at H₁ H₂
          unfold equiv at H₁ H₂
          have H₁' : n₁ + m₁' = m₁ + n₁' := by
            simpa only [Nat.add_comm n₁' m₁] using H₁
          have H₂' : n₂ + m₂' = m₂ + n₂' := by
            simpa only [Nat.add_comm n₂' m₂] using H₂
          calc
            (n₁ + n₂) + (m₁' + m₂') = n₁ + (n₂ + (m₁' + m₂')) := by rw [Nat.add_assoc]
            _ = n₁ + (n₂ + m₁' + m₂') := by rw [Nat.add_assoc]
            _ = n₁ + (m₁' + n₂ + m₂') := by rw [Nat.add_comm n₂ m₁']
            _ = n₁ + (m₁' + (n₂ + m₂')) := by rw [Nat.add_assoc]
            _ = (n₁ + m₁') + (n₂ + m₂') := by rw [Nat.add_assoc]
            _ = (m₁ + n₁') + (n₂ + m₂') := by rw [H₁']
            _ = (m₁ + n₁') + (m₂ + n₂') := by rw [H₂']
            _ = m₁ + (n₁' + (m₂ + n₂')) := by rw [Nat.add_assoc]
            _ = m₁ + (n₁' + m₂ + n₂') := by rw [Nat.add_assoc]
            _ = m₁ + (m₂ + n₁' + n₂') := by rw [Nat.add_comm n₁' m₂]
            _ = m₁ + (m₂ + (n₁' + n₂')) := by rw [Nat.add_assoc]
            _ = (n₁' + n₂') + (m₁ + m₂) := by
              rw [← Nat.add_assoc, Nat.add_comm (m₁ + m₂) (n₁' + n₂')])

-- Keep the custom operation's notation local to this file.
-- The statements below spell out Z.add to avoid Lean 4's competing Sum notation ⊕.
local infixl:60 (priority := high) " ⊕ " => Z.add

-- Use the named custom zero explicitly rather than shadowing numeric literals.
theorem Z.add_def : ∀ (n₁ m₁ n₂ m₂ : Nat),
  Z.add (Quotient.mk Z_setoid (n₁, m₁)) (Quotient.mk Z_setoid (n₂, m₂)) =
    Quotient.mk Z_setoid (n₁ + n₂, m₁ + m₂) := by
  intro n₁ m₁ n₂ m₂
  rfl

theorem Z.add_0_n : ∀ (n : Z), Z.add Z.zero n = n := by
  intro n
  refine Quotient.inductionOn (s := Z_setoid) n ?_
  intro p
  cases p with
  | mk n m =>
    change Z.add (Quotient.mk Z_setoid (0, 0)) (Quotient.mk Z_setoid (n, m)) = _
    rw [Z.add_def]
    simp only [Nat.zero_add]
    rfl

theorem Z.add_n_0 : ∀ (n : Z), Z.add n Z.zero = n := by
  intro n
  refine Quotient.inductionOn (s := Z_setoid) n ?_
  intro p
  cases p with
  | mk n m =>
    change Z.add (Quotient.mk Z_setoid (n, m)) (Quotient.mk Z_setoid (0, 0)) = _
    rw [Z.add_def]
    simp only [Nat.add_zero]
    rfl

theorem Z.add_comm : ∀ (n m : Z), Z.add n m = Z.add m n := by
  intro n m
  refine Quotient.inductionOn (s := Z_setoid) n ?_
  intro p
  refine Quotient.inductionOn (s := Z_setoid) m ?_
  intro q
  cases p with
  | mk n m =>
    cases q with
    | mk n' m' =>
      rw [Z.add_def, Z.add_def, Nat.add_comm n', Nat.add_comm m']

theorem Z.add_assoc : ∀ (n m p : Z), Z.add (Z.add n m) p = Z.add n (Z.add m p) := by
  intro n m p
  refine Quotient.inductionOn (s := Z_setoid) n ?_
  intro n
  refine Quotient.inductionOn (s := Z_setoid) m ?_
  intro m
  refine Quotient.inductionOn (s := Z_setoid) p ?_
  intro p
  cases n with
  | mk n₁ m₁ =>
    cases m with
    | mk n₂ m₂ =>
      cases p with
      | mk n₃ m₃ =>
        rw [Z.add_def, Z.add_def, Z.add_def, Z.add_def, Nat.add_assoc, Nat.add_assoc]
