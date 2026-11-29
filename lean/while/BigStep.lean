import Stmt

open Stmt

-- Big step semantics as a relation over Env
inductive BigStep : Stmt → Env → Env → Prop
  | SKIP : ∀ (s : Env), BigStep skip s s
  | ASN : ∀ (x : String) (a : AExp) (s : Env), BigStep (x :== a) s (bindVar x a s)
  | SEQ : ∀ (e₁ e₂ : Stmt) (s u t : Env),
      BigStep e₁ s u → BigStep e₂ u t → BigStep (e₁ ;; e₂) s t
  | IF_T : ∀ (b : BExp) (e₁ e₂ : Stmt) (s t : Env),
      b s → BigStep e₁ s t → BigStep (Stmt.ite b e₁ e₂) s t
  | IF_F : ∀ (b : BExp) (e₁ e₂ : Stmt) (s t : Env),
      ¬ b s → BigStep e₂ s t → BigStep (Stmt.ite b e₁ e₂) s t
  | WHILE_T : ∀ (b : BExp) (e₁ : Stmt) (s u t : Env),
      b s → BigStep e₁ s u → BigStep (Stmt.while b e₁) u t →
      BigStep (Stmt.while b e₁) s t
  | WHILE_F : ∀ (b : BExp) (e₁ : Stmt) (s : Env),
      ¬ b s → BigStep (Stmt.while b e₁) s s

def s0 : Env := env [("x", 3), ("y", 5)]
def s1 : Env := env [("x", 8), ("y", 5)]
def s2 : Env := env [("x", 8), ("y", 0)]

namespace BigStep

theorem L1 : s1 = bindVar "x" (x :+: y) s0 := by
  funext s
  simp only [s1, s0, aPlus, x, y, aVar, env, bindVar]
  by_cases h : s = "x"
  · subst s; decide
  · simp [h]

theorem L2 : s2 = bindVar "y" (aNum 0) s1 := by
  funext s
  simp only [s2, s1, aNum, env, bindVar]
  by_cases hx : s = "x"
  · subst s; decide
  · by_cases hy : s = "y" <;> simp [hx, hy]

def e1 : Stmt := "x" :== (x :+: y) ;; "y" :== aNum 0

theorem L3 : BigStep e1 s0 s2 := by
  apply SEQ _ _ s0 s1 s2
  · rw [L1]; exact ASN _ _ _
  · rw [L2]; exact ASN _ _ _

end BigStep

open BigStep

theorem BigStepDeterministic : ∀ (e : Stmt) (s s₁ s₂ : Env),
    BigStep e s s₁ → BigStep e s s₂ → s₁ = s₂ := by
  intro e s s₁ s₂ h₁
  induction h₁ generalizing s₂ with
  | SKIP s => intro h; cases h; rfl
  | ASN x a s => intro h; cases h; rfl
  | SEQ e₁ e₂ s u t h₁ h₂ ih₁ ih₂ =>
      intro h
      cases h with
      | SEQ _ _ _ u' _ h₁' h₂' =>
          have hu := ih₁ u' h₁'
          subst u'
          exact ih₂ _ h₂'
  | IF_T b e₁ e₂ s t hb h ih =>
      intro h'
      cases h' with
      | IF_T _ _ _ _ _ _ ht => exact ih _ ht
      | IF_F _ _ _ _ _ hn _ => exact False.elim (hn hb)
  | IF_F b e₁ e₂ s t hn h ih =>
      intro h'
      cases h' with
      | IF_T _ _ _ _ _ hb _ => exact False.elim (hn hb)
      | IF_F _ _ _ _ _ _ ht => exact ih _ ht
  | WHILE_T b e s u t hb h₁ h₂ ih₁ ih₂ =>
      intro h'
      cases h' with
      | WHILE_T _ _ _ u' _ _ h₁' h₂' =>
          have hu := ih₁ u' h₁'
          subst u'
          exact ih₂ _ h₂'
      | WHILE_F _ _ _ hn => exact False.elim (hn hb)
  | WHILE_F b e s hn =>
      intro h'
      cases h' with
      | WHILE_T _ _ _ _ _ hb _ _ => exact False.elim (hn hb)
      | WHILE_F => rfl

theorem BigStepDoesNotTerminate : ∀ (e : Stmt) (s₁ s₂ : Env),
    ¬ BigStep (Stmt.while (fun _ => True) e) s₁ s₂ := by
  intro e s₁ s₂ h
  generalize he : Stmt.while (fun _ => True) e = c at h
  induction h with
  | SKIP => cases he
  | ASN => cases he
  | SEQ => cases he
  | IF_T => cases he
  | IF_F => cases he
  | WHILE_T b e' s u t hb h₁ h₂ ih₁ ih₂ =>
      cases he
      exact ih₂ rfl
  | WHILE_F b e' s hn =>
      cases he
      exact hn True.intro

-- Inversion rules
@[simp] theorem BigStepSkipIff : ∀ {s t : Env}, BigStep skip s t ↔ s = t := by
  intro s t
  constructor
  · intro h; cases h; rfl
  · intro h; subst t; exact SKIP _

@[simp] theorem BigStepAssignIff : ∀ {x : String} {a : AExp} {s t : Env},
    BigStep (x :== a) s t ↔ t = bindVar x a s := by
  intro x a s t
  constructor
  · intro h; cases h; rfl
  · intro h; subst t; exact ASN _ _ _

@[simp] theorem BigStepSeqIff : ∀ {e₁ e₂ : Stmt} {s t : Env},
    BigStep (e₁ ;; e₂) s t ↔ ∃ (u : Env), BigStep e₁ s u ∧ BigStep e₂ u t := by
  intro e₁ e₂ s t
  constructor
  · intro h
    cases h with
    | SEQ _ _ _ u _ h₁ h₂ => exact ⟨u, h₁, h₂⟩
  · intro ⟨u, h₁, h₂⟩; exact SEQ _ _ _ u _ h₁ h₂

@[simp] theorem BigStepIteIff : ∀ {b : BExp} {e₁ e₂ : Stmt} {s t : Env},
    BigStep (Stmt.ite b e₁ e₂) s t ↔
    (b s ∧ BigStep e₁ s t) ∨ (¬ b s ∧ BigStep e₂ s t) := by
  intro b e₁ e₂ s t
  constructor
  · intro h
    cases h with
    | IF_T _ _ _ _ _ hb ht => exact Or.inl ⟨hb, ht⟩
    | IF_F _ _ _ _ _ hn ht => exact Or.inr ⟨hn, ht⟩
  · intro h
    cases h with
    | inl h => exact IF_T _ _ _ _ _ h.1 h.2
    | inr h => exact IF_F _ _ _ _ _ h.1 h.2

-- RHS matches LHS: omit simp to avoid looping.
theorem BigStepWhileIff : ∀ {b : BExp} {e : Stmt} {s t : Env},
    BigStep (Stmt.while b e) s t ↔
    (b s ∧ ∃ (u : Env), BigStep e s u ∧ BigStep (Stmt.while b e) u t) ∨
    (¬ b s ∧ s = t) := by
  intro b e s t
  constructor
  · intro h
    cases h with
    | WHILE_T _ _ _ u _ hb h₁ h₂ => exact Or.inl ⟨hb, u, h₁, h₂⟩
    | WHILE_F _ _ _ hn => exact Or.inr ⟨hn, rfl⟩
  · intro h
    cases h with
    | inl h =>
        obtain ⟨hb, u, h₁, h₂⟩ := h
        exact WHILE_T _ _ _ u _ hb h₁ h₂
    | inr h =>
        obtain ⟨hn, he⟩ := h
        subst t
        exact WHILE_F _ _ _ hn

-- RHS matches LHS: omit simp to avoid looping.
theorem BigStepWhileTrueIff : ∀ {b : BExp} {e : Stmt} {s t : Env}, b s →
    (BigStep (Stmt.while b e) s t ↔
      ∃ (u : Env), BigStep e s u ∧ BigStep (Stmt.while b e) u t) := by
  intro b e s t hb
  rw [BigStepWhileIff]
  simp [hb]

@[simp] theorem BigStepWhileFalseIff : ∀ {b : BExp} {e : Stmt} {s t : Env}, ¬ b s →
    (BigStep (Stmt.while b e) s t ↔ s = t) := by
  intro b e s t hn
  rw [BigStepWhileIff]
  simp [hn]
