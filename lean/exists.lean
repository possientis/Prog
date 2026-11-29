open Nat  -- zero_lt_succ

theorem L1 : ∃ (n : Nat), n > 0
  :=  Exists.intro 1
    (show 1 > 0 from zero_lt_succ 0)

theorem L2 : ∃ (n : Nat), n > 0
  := have H : 1 > 0 := zero_lt_succ 0; -- assert (1 > 0) as H in Coq
    Exists.intro 1 H

theorem L3 : ∃ (n : Nat), n > 0
  := ⟨1, zero_lt_succ 0⟩

theorem L4 : ∀ (n : Nat), n > 0 → ∃ (m : Nat), m < n
  := fun n (H : n > 0) => Exists.intro 0 H

theorem L5 : ∀ (n : Nat), n > 0 → ∃ (m : Nat), m < n
  := fun n (H : n > 0) => ⟨0,H⟩

theorem L6 : ∀ (n m p : Nat), n < m → m < p → ∃ (q : Nat), n < q ∧ q < p
  := fun n m p (H1 : n < m) (H2 : m < p) => Exists.intro m (And.intro H1 H2)

theorem L7 : ∀ (n m p : Nat), n < m → m < p → ∃ (q : Nat), n < q ∧ q < p
  := fun n m p (H1 : n < m) (H2 : m < p) => ⟨m, H1, H2⟩

--#check @Exists.intro
--#check @zero_lt_succ

--#check L1
--#check L2
--#check L3
--#check L4
--#check L5
--#check L6
--#check L7

section
variable (g : Nat → Nat → Nat)
variable (Hg : g 0 0 = 0)
include Hg

theorem T1 : ∃ (n : Nat), g n n = n := ⟨0,Hg⟩
theorem T2 : ∃ (n : Nat), g n 0 = n := ⟨0,Hg⟩
theorem T3 : ∃ (n : Nat), g 0 0 = n := ⟨0,Hg⟩
theorem T4 : ∃ (n : Nat), g n n = 0 := ⟨0,Hg⟩

--#check T1
--#check T2
--#check T3
--#check T4

set_option pp.explicit true -- display implicit arguments
--#print T1
--#print T2
--#print T3
--#print T4

end

--#check @Exists.elim

theorem L8 : ∀ (α : Type) (p q : α → Prop), (∃ (x : α), p x ∧ q x) → ∃ (x : α), q x ∧ p x
  :=  fun α (p q : α → Prop) (H : ∃ x, p x ∧ q x) =>
      show ∃ (x : α), q x ∧ p x from Exists.elim H
        (fun x H => Exists.intro x
          (show q x ∧ p x from ⟨H.right,H.left⟩))

--#check L8

theorem L9 : ∀ (α : Type) (p q : α → Prop), (∃ (x : α), p x ∧ q x) → ∃ (x : α), q x ∧ p x
  :=  fun α (p q : α → Prop) (H : ∃ x, p x ∧ q x) =>
      show ∃ (x : α), q x ∧ p x from Exists.elim H
        (fun x H =>⟨x,H.right,H.left⟩)


--#check L9


theorem L10 : ∀ (α : Type) (p q : α → Prop), (∃ (x : α), p x ∧ q x) → ∃ (x : α), q x ∧ p x
  := fun α (p q : α → Prop) (H : ∃ x, p x ∧ q x) =>
    match H with
    | ⟨x,H⟩ => ⟨x,H.right,H.left⟩

--#check L10

theorem L11 : ∀ (α : Type) (p q : α → Prop), (∃ (x : α), p x ∧ q x) → ∃ (x : α), q x ∧ p x
  := fun α (p q : α → Prop) (H : ∃ x, p x ∧ q x) =>
    match H with
    | ⟨(x:α),(H:p x ∧ q x)⟩ => ⟨x,H.right,H.left⟩

--#check L11

theorem L12 : ∀ (α : Type) (p q : α → Prop), (∃ (x : α), p x ∧ q x) → ∃ (x : α), q x ∧ p x
  := fun α (p q : α → Prop) (H : ∃ x, p x ∧ q x) =>
    match H with
    | ⟨x, H1, H2⟩ => ⟨x,H2,H1⟩

--#check L12


theorem L13 : ∀ (α : Type) (p q : α → Prop), (∃ (x : α), p x ∧ q x) → ∃ (x : α), q x ∧ p x
  := fun α (p q : α → Prop) (H : ∃ x, p x ∧ q x) =>
    let ⟨x,H1,H2⟩ := H; ⟨x,H2,H1⟩

--#check L13

-- Retain named pattern binders; Lean does not count their type annotations as uses.
set_option linter.unusedVariables false in
theorem L14 : ∀ (α : Type) (p q : α → Prop), (∃ (x : α), p x ∧ q x) → ∃ (x : α), q x ∧ p x
  := fun α (p q : α → Prop) ⟨x, (H1 : p x), (H2 : q x)⟩ => ⟨x,H2,H1⟩

--#check L14

def is_even (n : Nat) : Prop := ∃ (m : Nat), n = 2 * m

theorem L15 : ∀ (n m : Nat), is_even n → is_even m → is_even (n + m)
  := fun n m ⟨k,H⟩ ⟨k',H'⟩ => ⟨k + k',
     show n + m = 2 * (k + k') from calc
     n + m = 2 * k + m      := by rw [H]
     _   = 2 * k + 2 * k' := by rw [H']
     _   = 2 * (k + k')   := by rw [Nat.mul_add]
     ⟩

--#check L15

theorem L16 : ∀ (n m : Nat), is_even n → is_even m → is_even (n + m)
  := fun n m ⟨k,H⟩ ⟨k',H'⟩ => ⟨k + k', by rw [H, H', Nat.mul_add]⟩

--#check L16