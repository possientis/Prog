import HoareSyntax
import BigStep

open Hoare

-- Retain the explicit constructors and induction hypotheses of the soundness proof.
set_option linter.unusedVariables false

theorem HoareSound : ∀ (p q : Pred) (e : Stmt) (s t : Env),
    Hoare p e q → p s → BigStep e s t → q t := by
  intro p q e s t H
  induction H generalizing s t with
  | SKIP p =>
    intro Hp Hbig
    cases Hbig
    exact Hp
  | ASN p x a =>
    intro Hp Hbig
    cases Hbig
    exact Hp
  | SEQ p q r e₁ e₂ H₁ H₂ IH₁ IH₂ =>
    intro Hp Hbig
    obtain ⟨u, Hleft, Hright⟩ := BigStepSeqIff.mp Hbig
    exact IH₂ _ _ (IH₁ _ _ Hp Hleft) Hright
  | IF p q b e₁ e₂ H₁ H₂ IH₁ IH₂ =>
    intro Hp Hbig
    rcases BigStepIteIff.mp Hbig with ⟨Hb, Hbranch⟩ | ⟨Hb, Hbranch⟩
    · exact IH₁ _ _ ⟨Hp, Hb⟩ Hbranch
    · exact IH₂ _ _ ⟨Hp, Hb⟩ Hbranch
  | WHILE p b body Hbody IHbody =>
    have invariant : ∀ (e : Stmt) (s t : Env),
        BigStep e s t → e = Stmt.while b body → p s → p t ∧ ¬b t := by
      intro e s t Hbig
      induction Hbig with
      | SKIP s =>
        intro Heq
        cases Heq
      | ASN x a s =>
        intro Heq
        cases Heq
      | SEQ e₁ e₂ s u t H₁ H₂ IH₁ IH₂ =>
        intro Heq
        cases Heq
      | IF_T b' e₁ e₂ s t Hb Hbranch IH =>
        intro Heq
        cases Heq
      | IF_F b' e₁ e₂ s t Hb Hbranch IH =>
        intro Heq
        cases Heq
      | WHILE_T b' body' s u t Hb Hstep Hloop IHstep IHloop =>
        intro Heq Hp
        cases Heq
        exact IHloop rfl (IHbody _ _ ⟨Hp, Hb⟩ Hstep)
      | WHILE_F b' body' s Hb =>
        intro Heq Hp
        cases Heq
        exact ⟨Hp, Hb⟩
    intro Hp Hbig
    exact invariant _ _ _ Hbig rfl Hp
  | WEAKEN p p' q q' e Hpre Hbody Hpost IH =>
    intro Hp Hbig
    exact Hpost _ (IH _ _ (Hpre _ Hp) Hbig)
