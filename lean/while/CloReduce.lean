import Stmt
import Reduce

-- Reflexive, transitive closure of small step semantics
inductive CloReduce : Stmt → Env → Stmt → Env → Prop
  | cloRefl : ∀ (e : Stmt) (s : Env), CloReduce e s e s
  | cloStep : ∀ (e₁ e₂ e₃ : Stmt) (s₁ s₂ s₃ : Env),
      Reduce e₁ s₁ e₂ s₂ → CloReduce e₂ s₂ e₃ s₃ → CloReduce e₁ s₁ e₃ s₃

open CloReduce

-- Reduce is a sub-relation of CloReduce
 theorem ReduceCloReduce : ∀ (e₁ e₂ : Stmt) (s₁ s₂ : Env),
    Reduce e₁ s₁ e₂ s₂ → CloReduce e₁ s₁ e₂ s₂ := by
  intro e₁ e₂ s₁ s₂ h
  exact cloStep _ _ _ _ _ _ h (cloRefl _ _)

-- CloReduce is indeed a transitive relation
 theorem CloReduceTrans : ∀ (e₁ e₂ e₃ : Stmt) (s₁ s₂ s₃ : Env),
    CloReduce e₁ s₁ e₂ s₂ → CloReduce e₂ s₂ e₃ s₃ → CloReduce e₁ s₁ e₃ s₃ := by
  intro e₁ e₂ e₃ s₁ s₂ s₃ h
  induction h generalizing e₃ s₃ with
  | cloRefl e s => exact fun h => h
  | cloStep e₁ e₂ e₃ s₁ s₂ s₃ hr _ ih =>
      intro ht
      exact cloStep _ _ _ _ _ _ hr (ih _ _ ht)

-- Expresses that a relation is reflexive and transitive
 def Closure {α : Type} (r : α → α → Prop) : Prop :=
  (∀ (x : α), r x x) ∧ (∀ (x y z : α), r x y → r y z → r x z)

-- CloReduce is indeed the smallest reflexive transitive relation
-- on Stmt × Env, which contains the relation Reduce
 theorem CloReduceMinimal : ∀ (r : Stmt × Env → Stmt × Env → Prop),
    Closure r →
    (∀ (e₁ e₂ : Stmt) (s₁ s₂ : Env), Reduce e₁ s₁ e₂ s₂ → r (e₁, s₁) (e₂, s₂)) →
    ∀ (e₁ e₂ : Stmt) (s₁ s₂ : Env), CloReduce e₁ s₁ e₂ s₂ → r (e₁, s₁) (e₂, s₂) := by
  intro r hc hr e₁ e₂ s₁ s₂ h
  obtain ⟨hrefl, htrans⟩ := hc
  induction h with
  | cloRefl e s => exact hrefl (e, s)
  | cloStep e₁ e₂ e₃ s₁ s₂ s₃ hstep _ ih =>
      exact htrans _ _ _ (hr _ _ _ _ hstep) ih
