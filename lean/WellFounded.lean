universe u

-- Keep the custom WellFounded distinct from Lean 4's built-in declaration.
namespace WellFoundedStudy

def LEM   : Prop := ∀ (A : Prop), A ∨ ¬ A
def IRREL : Prop := ∀ (A : Prop) (p q : A), p = q

-- Proof irrelevance is true in Lean by default, unlike Coq
theorem L1 : IRREL := by
  intro A p q
  simp

theorem L2 : IRREL := fun (A : Prop) (_p : A) (_q : A) => rfl

inductive Accessible {α : Type u} (r : α → α → Prop) : α → Prop
| MkAcc : ∀ (x : α), (∀ (y : α), r y x → Accessible r y) → Accessible r x

def WellFounded {α : Type u} (r : α → α → Prop) : Prop := ∀ (x : α), Accessible r x

theorem LessThanAccIsAcc : ∀ {α : Type u} (r : α → α → Prop) (x y : α),
  r y x → Accessible r x → Accessible r y := by
  intro α r x y R Ax
  cases Ax with
  | MkAcc _ H => exact H y R

theorem AllNatsAccessible : ∀ (n : Nat), Accessible (· < ·) n := by
  intro n
  induction n with
  | zero =>
    constructor
    intro n H
    exact False.elim (Nat.not_lt_zero n H)
  | succ n IH =>
    constructor
    intro m H
    cases Decidable.em (m = n) with
    | inl H' => subst m; exact IH
    | inr H' =>
      have H1 := Nat.le_of_succ_le_succ H
      have H2 := Nat.lt_or_eq_of_le H1
      cases H2 with
      | inl H2 => exact LessThanAccIsAcc (· < ·) n m H2 IH
      | inr H2 => exact False.elim (H' H2)

theorem LtWellFounded : @WellFounded Nat (· < ·) := by
  unfold WellFounded
  intro n
  apply AllNatsAccessible

def Reflexive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (x : α), r x x

def AntiSym {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (x y : α), r x y → r y x → x = y

def Transitive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (x y z : α), r x y → r y z → r x z

def Total {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (x y : α), r x y ∨ r y x

def TotalOrder {α : Type u} (r : α → α → Prop) : Prop :=
  Reflexive r ∧ AntiSym r ∧ Transitive r ∧ Total r

def Minimal {α : Type u} (r : α → α → Prop) (x : α) : Prop :=
  ∀ (y : α), r y x → x = y

inductive Embedding (β α : Type u) : Type u
| Embed : ∀ (j : β → α), (∀ (x y : β), j x = j y → x = y) → Embedding β α

open Embedding

def restrict {α β : Type u} : Embedding β α → (α → α → Prop) → (β → β → Prop)
| (Embed j _), r, x, y => r (j x) (j y)

-- Every non-empty subset has a minimal element
def HasMinProp {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (β : Type u) (e : Embedding β α) (_y : β), -- non-empty embedding
    ∃ (z : β), Minimal (restrict e r) z

def WellOrder {α : Type u} (r : α → α → Prop) : Prop :=
  TotalOrder r ∧ HasMinProp r

-- returns a 'strict' counterpart of a given relation
def strict {α : Type u} (r : α → α → Prop) (x y : α) : Prop :=
  r x y ∧ ¬ x = y

theorem LeReflexive : Reflexive (α := Nat) (· ≤ ·) := by
  unfold Reflexive
  exact Nat.le_refl

theorem LeAntiSym : AntiSym (α := Nat) (· ≤ ·) := by
  unfold AntiSym
  exact fun _ _ => Nat.le_antisymm

theorem LeTransitive : Transitive (α := Nat) (· ≤ ·) := by
  unfold Transitive
  exact fun _ _ _ => Nat.le_trans

theorem nat_total_order : ∀ (m n : Nat), ¬ m = n → m < n ∨ n < m := by
  intro m n H
  cases Decidable.em (m ≤ n) with
  | inl Hle => exact Or.inl (Nat.lt_of_le_of_ne Hle H)
  | inr Hle => exact Or.inr (Nat.lt_of_not_ge Hle)

theorem LeTotal : Total (α := Nat) (· ≤ ·) := by
  unfold Total
  intro m n
  cases Decidable.em (m = n) with
  | inl H => subst m; exact Or.inl (Nat.le_refl n)
  | inr H =>
    cases nat_total_order m n H with
    | inl H => exact Or.inl (Nat.le_of_lt H)
    | inr H => exact Or.inr (Nat.le_of_lt H)

theorem LeTotalOrder : TotalOrder (α := Nat) (· ≤ ·) := by
  unfold TotalOrder
  constructor
  · apply LeReflexive
  · constructor
    · apply LeAntiSym
    · constructor
      · apply LeTransitive
      · apply LeTotal

theorem LeHasMinProp : LEM → HasMinProp (α := Nat) (· ≤ ·) := by
  intro L β e x
  cases e with
  | Embed j p =>
    unfold Minimal restrict
    generalize E : j x = n
    have H : j x ≤ n := by rw [E]; exact Nat.le_refl n
    clear E
    revert H
    revert p
    revert x
    revert j
    revert β
    induction n with
    | zero =>
      intro β j x p H
      refine ⟨x, ?_⟩
      intro y H'
      apply p
      have H1 : j x = 0 := Nat.eq_zero_of_le_zero H
      have H2 : j y = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans H' H)
      rw [H1, H2]
    | succ n IH =>
      intro β j x p H
      cases Nat.lt_or_eq_of_le H with
      | inl H => exact IH β j x p (Nat.le_of_succ_le_succ H)
      | inr H =>
        cases L (∃ (y : β), j y ≤ n) with
        | inl H' =>
          obtain ⟨x', Hx'⟩ := H'
          exact IH β j x' p Hx'
        | inr H' =>
          refine ⟨x, ?_⟩
          intro y H0
          have H1 : j y ≤ n + 1 := by rw [← H]; exact H0
          cases Nat.lt_or_eq_of_le H1 with
          | inl H0 =>
            exact False.elim (H' ⟨y, Nat.le_of_succ_le_succ H0⟩)
          | inr H0 =>
            apply p
            rw [H0, H]

theorem LeWellOrder : LEM → WellOrder (α := Nat) (· ≤ ·) := by
  intro L
  unfold WellOrder
  constructor
  · apply LeTotalOrder
  · exact LeHasMinProp L

def NotAccessibleType {α : Type u} (r : α → α → Prop) : Type u :=
  { x : α // ¬ Accessible r x }

def NotAccessibleInj {α : Type u} (r : α → α → Prop) : NotAccessibleType r → α :=
  Subtype.val

theorem NotAccessibleInjInj : ∀ {α : Type u} (r : α → α → Prop),
  ∀ (x y : NotAccessibleType r),
    NotAccessibleInj r x = NotAccessibleInj r y → x = y := by
  intro α r x y H
  cases x with
  | mk x p =>
    cases y with
    | mk y q =>
      change x = y at H
      subst y
      have H' : p = q := by simp
      rw [H']

def NotAccessibleEmbedding {α : Type u} (r : α → α → Prop)
  : Embedding (NotAccessibleType r) α := Embed
    (NotAccessibleInj r)
    (NotAccessibleInjInj r)

theorem WellOrderAllAccessible : ∀ {α : Type u} (r : α → α → Prop),
  LEM → WellOrder r → ∀ (x : α), Accessible (strict r) x := by
  intro α r L H x
  obtain ⟨⟨_H1, _H2, _H3, _H4⟩, H5⟩ := H
  cases L (Accessible (strict r) x) with
  | inl H => exact H
  | inr H =>
    -- Minimize the embedding of the non-accessible elements.
    obtain ⟨⟨z, p⟩, Hmin⟩ :=
      H5 (NotAccessibleType (strict r)) (NotAccessibleEmbedding (strict r)) ⟨x, H⟩
    exfalso
    apply p
    constructor
    intro y Hy
    cases L (Accessible (strict r) y) with
    | inl H' => exact H'
    | inr H' =>
      have Hzy : (⟨z, p⟩ : NotAccessibleType (strict r)) = ⟨y, H'⟩ :=
        Hmin ⟨y, H'⟩ Hy.1
      have Hzy' : z = y := congrArg Subtype.val Hzy
      exact False.elim (Hy.2 Hzy'.symm)

-- If r is a well-order, then (strict r) is well-founded
theorem WellOrderWF : ∀ {α : Type u} (r : α → α → Prop),
  LEM → WellOrder r → WellFounded (strict r) := by
  intro α r L H
  unfold WellFounded
  exact WellOrderAllAccessible r L H

-- Acc is defined by Lean.
theorem acc_Accessible : ∀ {α : Type u} (r : α → α → Prop) (x : α),
  Accessible r x ↔ Acc r x := by
  intro α r x
  constructor
  · intro H
    induction H with
    | MkAcc x _H IH =>
      constructor
      intro y H'
      exact IH y H'
  · intro H
    induction H with
    | intro x _H IH =>
      constructor
      intro y H'
      exact IH y H'

-- _root_.WellFounded is defined by Lean.
theorem well_founded_WellFounded : ∀ {α : Type u} (r : α → α → Prop),
  WellFounded r ↔ _root_.WellFounded r := by
  intro α r
  constructor
  · intro H
    constructor
    intro x
    rw [← acc_Accessible]
    exact H x
  · intro H
    unfold WellFounded
    intro x
    rw [acc_Accessible]
    cases H with
    | intro H => exact H x

set_option linter.defProp false in
def AccessibleInv2 : ∀ {α : Type u} (r : α → α → Prop) (x : α),
  Accessible r x → ∀ (y : α), r y x → Accessible r y := by
  intro α r x H
  cases H with
  | MkAcc _ H => exact H

-- same as Coq pretty much: the explicit pattern-matching version.
set_option linter.defProp false in
def AccessibleInv : ∀ {α : Type u} (r : α → α → Prop) (x : α),
  Accessible r x → ∀ (y : α), r y x → Accessible r y :=
  fun {α : Type u} (r : α → α → Prop) (x : α) (p : Accessible r x) =>
    match p with
    | .MkAcc _ q => q

/-
-- The original primitive-fix attempt has no recursive-call binder:
def WFRecursion_F : ∀ {α : Type u} (r : α → α → Prop) (c : α → Type u),
  (∀ (x : α), (∀ (y : α), r y x → c y) → c x) →
  ∀ (x : α), Accessible r x → c x :=
  fun {α : Type u} (r : α → α → Prop) (c : α → Type u)
      (IH : ∀ (x : α), (∀ (y : α), r y x → c y) → c x)
      (x : α) (p : Accessible r x) =>
    IH x (fun (y : α) (H : r y x) => _)
Lean 4 supplies WellFounded.fix (see below); the custom recursor version
WFRecursion_F retains the direct accessibility-based construction.
-/

-- Syntax reminder
def fac : ∀ (_α : Type u), Nat → Nat
| _, 0 => 1
| _α, Nat.succ n => Nat.succ n * fac _α n

/- The original direct recursive attempt (not an active declaration):
def WFRecursion_F : ∀ (α : Type u) (r : α → α → Prop) (c : α → Type u),
  (∀ (x : α), (∀ (y : α), r y x → c y) → c x) →
  ∀ (x : α), Accessible r x → c x
| α, r, c, IH, x, Accessible.MkAcc _ f =>
  IH x (fun y H => WFRecursion_F α r c IH y (f y H))
The following explicit recursor avoids relying on inferred termination.
-/

-- #check @Accessible.recOn

-- Trying again with Accessible.recOn, woohoo !!
-- Like Lean's WellFounded.fixF, elimination from accessibility in Prop
-- into Type is noncomputable; retain this explicit custom recursor lesson.
noncomputable def WFRecursion_F : ∀ {α : Type u} (r : α → α → Prop) (c : α → Type u),
  (∀ (x : α), (∀ (y : α), r y x → c y) → c x) →
  ∀ (x : α), Accessible r x → c x :=
  fun {α : Type u} (r : α → α → Prop) (c : α → Type u)
      (IH : ∀ (x : α), (∀ (y : α), r y x → c y) → c x)
      (x : α) (p : Accessible r x) =>
    @Accessible.recOn α r (fun x _ => c x) x p
      (fun (z : α) (_f : ∀ (y : α), r y z → Accessible r y)
        (g : ∀ (y : α), r y z → c y) => IH z g)

-- #check @_root_.WellFounded.fix -- counterpart of Fix in Coq

noncomputable def WFRecursion : ∀ {α : Type u} (r : α → α → Prop),
  WellFounded r →
  ∀ (c : α → Type u),
  (∀ (x : α), (∀ (y : α), r y x → c y) → c x) →
  ∀ (x : α), c x :=
  fun {α : Type u} (r : α → α → Prop) (H : WellFounded r) (c : α → Type u)
      (IH : ∀ (x : α), (∀ (y : α), r y x → c y) → c x)
      (x : α) => WFRecursion_F r c IH x (H x)

end WellFoundedStudy
