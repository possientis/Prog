open Classical

--#check @em

def U (p : Prop) (x : Prop) : Prop := x = True ∨ p
def V (p : Prop) (x : Prop) : Prop := x = False ∨ p

theorem exU : ∀ (p : Prop), ∃ (x : Prop), U p x := by
  intro p
  exists True
  left
  rfl

theorem exV : ∀ (p : Prop), ∃ (x : Prop), V p x := by
  intro p
  exists False
  left
  rfl

noncomputable def u (p : Prop) := choose (exU p)
noncomputable def v (p : Prop) := choose (exV p)

theorem u_def : ∀ (p : Prop), U p (u p) := by
  intro p
  exact choose_spec (exU p)

theorem v_def : ∀ (p : Prop), V p (v p) := by
  intro p
  exact choose_spec (exV p)

theorem not_uv_or_p : ∀ (p : Prop), (u p ≠ v p) ∨ p := by
  intro p
  cases u_def p with
  | inl H1 =>
    cases v_def p with
    | inl H2 =>
      left
      rw [H1, H2]
      intro H
      have H3 : True ↔ False := by rw [← H]
      exact H3.mp True.intro
    | inr H2 => exact Or.inr H2
  | inr H1 => exact Or.inr H1

-- Complete the original unfinished proof: under p, U p and V p coincide.
theorem p_implies_uv : ∀ (p : Prop), p → u p = v p := by
  intro p hp
  have hpred : U p = V p := funext fun x =>
    propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
  have hchoice : ∀ hU hV,
      @Classical.choose Prop (U p) hU = @Classical.choose Prop (V p) hV := by
    rw [hpred]
    intro hU hV
    rfl
  exact hchoice (exU p) (exV p)
