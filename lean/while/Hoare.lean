import Stmt
import Subst
import BigStep

open Stmt

-- Semantic partial correctness (separate from the syntactic Hoare system).
def Hoare (p : Pred) (e : Stmt) (q : Pred) : Prop :=
  ∀ (s t : Env), p s → BigStep e s t → q t

theorem skip_intro : ∀ (p : Pred), Hoare p skip p := by
  intro p s t hp h
  cases h
  exact hp

theorem assign_intro : ∀ (p : Pred) (x : String) (a : AExp),
    Hoare (subst x a p) (x :== a) p := by
  intro p x a s t hp h
  cases h
  exact hp

theorem seq_intro : ∀ (p q r : Pred) (e₁ e₂ : Stmt),
    Hoare p e₁ q → Hoare q e₂ r → Hoare p (e₁ ;; e₂) r := by
  intro p q r e₁ e₂ h₁ h₂ s t hp h
  cases h with
  | SEQ _ _ _ u _ h₃ h₄ => exact h₂ u t (h₁ s u hp h₃) h₄

theorem ite_intro : ∀ (p q : Pred) (b : BExp) (e₁ e₂ : Stmt),
    Hoare (fun s => p s ∧ b s) e₁ q →
    Hoare (fun s => p s ∧ ¬ b s) e₂ q →
    Hoare p (Stmt.ite b e₁ e₂) q := by
  intro p q b e₁ e₂ h₁ h₂ s t hp h
  cases h with
  | IF_T _ _ _ _ _ hb ht => exact h₁ s t ⟨hp, hb⟩ ht
  | IF_F _ _ _ _ _ hn ht => exact h₂ s t ⟨hp, hn⟩ ht

theorem while_intro : ∀ (p : Pred) (b : BExp) (e₁ : Stmt),
    Hoare (fun s => p s ∧ b s) e₁ p →
    Hoare p (Stmt.while b e₁) (fun s => p s ∧ ¬ b s) := by
  intro p b e₁ hbody s t hp h
  generalize he : Stmt.while b e₁ = c at h
  induction h with
  | SKIP => cases he
  | ASN => cases he
  | SEQ => cases he
  | IF_T => cases he
  | IF_F => cases he
  | WHILE_T b' e' s u t hb h₁ h₂ ih₁ ih₂ =>
      cases he
      exact ih₂ (hbody s u ⟨hp, hb⟩ h₁) rfl
  | WHILE_F b' e' s hn =>
      cases he
      exact ⟨hp, hn⟩

theorem weaken_intro : ∀ (p p' q q' : Pred) (e₁ : Stmt),
    (∀ s, p' s → p s) → Hoare p e₁ q →
    (∀ s, q s → q' s) → Hoare p' e₁ q' := by
  intro p p' q q' e₁ h₁ h₂ h₃ s t hp h
  exact h₃ t (h₂ s t (h₁ s hp) h)

theorem weaken_left : ∀ (p p' q : Pred) (e₁ : Stmt),
    (∀ s, p' s → p s) → Hoare p e₁ q → Hoare p' e₁ q := by
  intro p p' q e₁ h₁ h₂
  exact weaken_intro p p' q q e₁ h₁ h₂ (fun _ h => h)

theorem weaken_right : ∀ (p q q' : Pred) (e₁ : Stmt),
    Hoare p e₁ q → (∀ s, q s → q' s) → Hoare p e₁ q' := by
  intro p q q' e₁ h₁ h₂
  exact weaken_intro p p q q' e₁ (fun _ h => h) h₁ h₂

theorem skip_intro' : ∀ (p q : Pred),
    (∀ s, p s → q s) → Hoare p skip q := by
  intro p q h
  exact weaken_left q p q skip h (skip_intro q)

theorem assign_intro' : ∀ (p q : Pred) (x : String) (a : AExp),
    (∀ s, p s → subst x a q s) → Hoare p (x :== a) q := by
  intro p q x a h
  exact weaken_left (subst x a q) p q (x :== a) h (assign_intro q x a)

theorem seq_intro' : ∀ (p q r : Pred) (e₁ e₂ : Stmt),
    Hoare q e₂ r → Hoare p e₁ q → Hoare p (e₁ ;; e₂) r := by
  intro p q r e₁ e₂ h₁ h₂
  exact seq_intro p q r e₁ e₂ h₂ h₁

theorem while_intro' : ∀ (p q i : Pred) (b : BExp) (e₁ : Stmt),
    Hoare (fun s => i s ∧ b s) e₁ i →
    (∀ s, p s → i s) → (∀ s, ¬ b s → i s → q s) →
    Hoare p (Stmt.while b e₁) q := by
  intro p q i b e₁ h₁ h₂ h₃
  exact weaken_intro i p (fun s => i s ∧ ¬ b s) q (Stmt.while b e₁)
    h₂ (while_intro i b e₁ h₁) (fun s h => h₃ s h.2 h.1)
