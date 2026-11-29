import Stmt
import BigStep
import Reduce
import CloReduce

open Stmt
open Reduce
open CloReduce

-- Keep explicit induction binders to exhibit the semantic derivations.
set_option linter.unusedVariables false

theorem SeqCompatL : ∀ (e₁ e₁' e₂ : Stmt) (s s' : Env),
    CloReduce e₁ s e₁' s' → CloReduce (e₁ ;; e₂) s (e₁' ;; e₂) s' := by
  intro e₁ e₁' e₂ s s' H
  induction H with
  | cloRefl e s => exact cloRefl _ _
  | cloStep e₁ e₁' e₁'' s s' s'' Hstep Hrest IH =>
    exact cloStep _ _ _ _ _ _ (SEQ_STEP _ _ _ _ _ Hstep) IH

theorem BigStepCloReduce : ∀ (e : Stmt) (s t : Env),
    BigStep e s t → CloReduce e s skip t := by
  intro e s t H
  induction H with
  | SKIP s => exact cloRefl _ _
  | ASN x a s =>
    exact cloStep _ _ _ _ _ _ (Reduce.ASN _ _ _) (cloRefl _ _)
  | SEQ e₁ e₂ s u t H₁ H₂ IH₁ IH₂ =>
    apply CloReduceTrans _ (skip ;; e₂) _ s u t
    · exact SeqCompatL _ _ _ _ _ IH₁
    · exact cloStep _ _ _ _ _ _ (SEQ_SKIP _ _) IH₂
  | IF_T b e₁ e₂ s t Hb Hbody IH =>
    exact cloStep _ _ _ _ _ _ (Reduce.IF_T _ _ _ _ Hb) IH
  | IF_F b e₁ e₂ s t Hb Hbody IH =>
    exact cloStep _ _ _ _ _ _ (Reduce.IF_F _ _ _ _ Hb) IH
  | WHILE_T b body s u t Hb Hbody Hloop IHbody IHloop =>
    refine cloStep _ _ _ _ _ _ (Reduce.WHILE b body s) ?_
    refine cloStep _ _ _ _ _ _ (Reduce.IF_T _ _ _ _ Hb) ?_
    apply CloReduceTrans _ (skip ;; Stmt.while b body) _ s u t
    · exact SeqCompatL _ _ _ _ _ IHbody
    · exact cloStep _ _ _ _ _ _ (SEQ_SKIP _ _) IHloop
  | WHILE_F b body s Hb =>
    exact cloStep _ _ _ _ _ _ (Reduce.WHILE b body s)
      (cloStep _ _ _ _ _ _ (Reduce.IF_F _ _ _ _ Hb) (cloRefl _ _))

theorem ReduceBigStep : ∀ (e₁ e₂ : Stmt) (s₁ s₂ s₃ : Env),
    Reduce e₁ s₁ e₂ s₂ → BigStep e₂ s₂ s₃ → BigStep e₁ s₁ s₃ := by
  intro e₁ e₂ s₁ s₂ s₃ H
  induction H generalizing s₃ with
  | ASN x a s =>
    intro Hfinal
    cases Hfinal
    exact BigStep.ASN _ _ _
  | SEQ_STEP e₁ e₁' e₂ s s' Hstep IH =>
    intro Hfinal
    obtain ⟨u, Hleft, Hright⟩ := BigStepSeqIff.mp Hfinal
    exact BigStep.SEQ _ _ _ _ _ (IH _ Hleft) Hright
  | SEQ_SKIP e s =>
    intro Hfinal
    exact BigStep.SEQ _ _ _ _ _ (BigStep.SKIP _) Hfinal
  | IF_T b e₁ e₂ s Hb =>
    intro Hfinal
    exact BigStep.IF_T _ _ _ _ _ Hb Hfinal
  | IF_F b e₁ e₂ s Hb =>
    intro Hfinal
    exact BigStep.IF_F _ _ _ _ _ Hb Hfinal
  | WHILE b body s =>
    intro Hfinal
    rcases BigStepIteIff.mp Hfinal with ⟨Hb, Hseq⟩ | ⟨Hb, Hskip⟩
    · obtain ⟨u, Hbody, Hloop⟩ := BigStepSeqIff.mp Hseq
      exact BigStep.WHILE_T _ _ _ _ _ Hb Hbody Hloop
    · have Heq : s = s₃ := BigStepSkipIff.mp Hskip
      cases Heq
      exact BigStep.WHILE_F _ _ _ Hb

theorem CloReduceBigStep : ∀ (e : Stmt) (s t : Env),
    CloReduce e s skip t → BigStep e s t := by
  have general : ∀ (e e' : Stmt) (s t : Env),
      CloReduce e s e' t → e' = skip → BigStep e s t := by
    intro e e' s t H
    induction H with
    | cloRefl e s =>
      intro Heq
      cases Heq
      exact BigStep.SKIP _
    | cloStep e₁ e₂ e₃ s₁ s₂ s₃ Hstep Hrest IH =>
      intro Heq
      exact ReduceBigStep _ _ _ _ _ Hstep (IH Heq)
  intro e s t H
  exact general _ _ _ _ H rfl

theorem BigStepCloReduceEquiv : ∀ (e : Stmt) (s t : Env),
    BigStep e s t ↔ CloReduce e s skip t := by
  intro e s t
  exact ⟨BigStepCloReduce e s t, CloReduceBigStep e s t⟩
