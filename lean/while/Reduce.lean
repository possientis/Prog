import Stmt

open Stmt

axiom LEM : ∀ (p : Prop), p ∨ ¬p

-- Small step semantics, aka reduction relation
inductive Reduce : Stmt → Env → Stmt → Env → Prop
  | ASN : ∀ (x : String) (a : AExp) (s : Env),
      Reduce (assign x a) s skip (bindVar x a s)
  | SEQ_STEP : ∀ (e₁ e₁' e₂ : Stmt) (s s' : Env),
      Reduce e₁ s e₁' s' → Reduce (e₁ ;; e₂) s (e₁' ;; e₂) s'
  | SEQ_SKIP : ∀ (e : Stmt) (s : Env), Reduce (skip ;; e) s e s
  | IF_T : ∀ (b : BExp) (e₁ e₂ : Stmt) (s : Env),
      b s → Reduce (Stmt.ite b e₁ e₂) s e₁ s
  | IF_F : ∀ (b : BExp) (e₁ e₂ : Stmt) (s : Env),
      ¬ b s → Reduce (Stmt.ite b e₁ e₂) s e₂ s
  | WHILE : ∀ (b : BExp) (e : Stmt) (s : Env),
      Reduce (Stmt.while b e) s (Stmt.ite b (e ;; Stmt.while b e) skip) s

open Reduce

-- Predicate expressing that no further reduction is possible
 def Value (e : Stmt) (s : Env) : Prop :=
  ¬ (∃ (e' : Stmt) (s' : Env), Reduce e s e' s')

-- Sequential statement always reduces
 theorem seqReduce : ∀ (e₁ e₂ : Stmt) (s : Env),
    ∃ (e' : Stmt) (s' : Env), Reduce (e₁ ;; e₂) s e' s' := by
  intro e₁
  induction e₁ with
  | skip => intro e₂ s; exact ⟨e₂, s, SEQ_SKIP e₂ s⟩
  | assign x a =>
      intro e₂ s
      exact ⟨skip ;; e₂, bindVar x a s, SEQ_STEP _ _ _ _ _ (ASN x a s)⟩
  | seq e₁ e₁' ih _ =>
      intro e₂ s
      obtain ⟨e, s', h⟩ := ih e₁' s
      exact ⟨e ;; e₂, s', SEQ_STEP _ _ _ _ _ h⟩
  | ite b e₁ e₁' _ _ =>
      intro e₂ s
      cases LEM (b s) with
      | inl h => exact ⟨e₁ ;; e₂, s, SEQ_STEP _ _ _ _ _ (IF_T _ _ _ _ h)⟩
      | inr h => exact ⟨e₁' ;; e₂, s, SEQ_STEP _ _ _ _ _ (IF_F _ _ _ _ h)⟩
  | «while» b e₁ _ =>
      intro e₂ s
      exact ⟨Stmt.ite b (e₁ ;; Stmt.while b e₁) skip ;; e₂, s,
        SEQ_STEP _ _ _ _ _ (WHILE b e₁ s)⟩

 theorem ValueIsSkip : ∀ (e : Stmt) (s : Env), Value e s ↔ e = skip := by
  intro e s
  constructor
  · intro h
    cases e with
    | skip => rfl
    | assign x a => exact False.elim (h ⟨skip, bindVar x a s, ASN x a s⟩)
    | seq e₁ e₂ => exact False.elim (h (seqReduce e₁ e₂ s))
    | ite b e₁ e₂ =>
        cases LEM (b s) with
        | inl hb => exact False.elim (h ⟨e₁, s, IF_T _ _ _ _ hb⟩)
        | inr hb => exact False.elim (h ⟨e₂, s, IF_F _ _ _ _ hb⟩)
    | «while» b e => exact False.elim (h ⟨_, s, WHILE b e s⟩)
  · intro h
    subst e
    intro ⟨e', s', hr⟩
    cases hr

 theorem ReduceDeterministic : ∀ (e e₁ e₂ : Stmt) (s s₁ s₂ : Env),
    Reduce e s e₁ s₁ → Reduce e s e₂ s₂ → e₁ = e₂ ∧ s₁ = s₂ := by
  intro e e₁ e₂ s s₁ s₂ h₁
  induction h₁ generalizing e₂ s₂ with
  | ASN x a s =>
      intro h₂
      cases h₂
      exact ⟨rfl, rfl⟩
  | SEQ_STEP e e' tail s s' h ih =>
      intro h₂
      cases h₂ with
      | SEQ_STEP _ e'' _ _ _ h' =>
          obtain ⟨he, hs⟩ := ih _ _ h'
          exact ⟨congrArg (fun x => x ;; tail) he, hs⟩
      | SEQ_SKIP => cases h
  | SEQ_SKIP e s =>
      intro h₂
      cases h₂ with
      | SEQ_STEP _ _ _ _ _ h => cases h
      | SEQ_SKIP => exact ⟨rfl, rfl⟩
  | IF_T b e₁ e₂ s hb =>
      intro h₂
      cases h₂ with
      | IF_T => exact ⟨rfl, rfl⟩
      | IF_F _ _ _ _ hn => exact False.elim (hn hb)
  | IF_F b e₁ e₂ s hn =>
      intro h₂
      cases h₂ with
      | IF_T _ _ _ _ hb => exact False.elim (hn hb)
      | IF_F => exact ⟨rfl, rfl⟩
  | WHILE b e s =>
      intro h₂
      cases h₂
      exact ⟨rfl, rfl⟩

 theorem ReduceSkipIff : ∀ (e : Stmt) (s t : Env), ¬ Reduce skip s e t := by
  intro e s t h
  cases h

@[simp] theorem ReduceSeqIff : ∀ (e₁ e₂ e' : Stmt) (s s' : Env),
    Reduce (e₁ ;; e₂) s e' s' ↔
    (∃ (e₁' : Stmt), Reduce e₁ s e₁' s' ∧ e' = (e₁' ;; e₂)) ∨
    (e₁ = skip ∧ e' = e₂ ∧ s' = s) := by
  intro e₁ e₂ e' s s'
  constructor
  · intro h
    cases h with
    | SEQ_STEP _ e₁' _ _ _ hr => exact Or.inl ⟨e₁', hr, rfl⟩
    | SEQ_SKIP => exact Or.inr ⟨rfl, rfl, rfl⟩
  · intro h
    rcases h with ⟨e₁', hr, he⟩ | ⟨h₁, h₂, hs⟩
    · subst e'
      exact SEQ_STEP _ _ _ _ _ hr
    · subst e₁
      subst e'
      subst s'
      exact SEQ_SKIP _ _

@[simp] theorem ReduceIteIff : ∀ (b : BExp) (e₁ e₂ e' : Stmt) (s s' : Env),
    Reduce (Stmt.ite b e₁ e₂) s e' s' ↔
    (b s ∧ e' = e₁ ∧ s' = s) ∨ (¬ b s ∧ e' = e₂ ∧ s' = s) := by
  intro b e₁ e₂ e' s s'
  constructor
  · intro h
    cases h with
    | IF_T _ _ _ _ hb => exact Or.inl ⟨hb, rfl, rfl⟩
    | IF_F _ _ _ _ hb => exact Or.inr ⟨hb, rfl, rfl⟩
  · intro h
    rcases h with ⟨hb, he, hs⟩ | ⟨hb, he, hs⟩
    · subst e'; subst s'; exact IF_T _ _ _ _ hb
    · subst e'; subst s'; exact IF_F _ _ _ _ hb

 theorem ReduceWhileIff : ∀ (b : BExp) (e e' : Stmt) (s s' : Env),
    Reduce (Stmt.while b e) s e' s' ↔
    e' = Stmt.ite b (e ;; Stmt.while b e) skip ∧ s' = s := by
  intro b e e' s s'
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨he, hs⟩
    subst e'; subst s'; exact WHILE _ _ _

 theorem ReduceAssignIff : ∀ (x : String) (a : AExp) (e' : Stmt) (s s' : Env),
    Reduce (x :== a) s e' s' ↔ e' = skip ∧ s' = bindVar x a s := by
  intro x a e' s s'
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨he, hs⟩
    subst e'; subst s'; exact ASN _ _ _
