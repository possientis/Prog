axiom propext2 {p q : Prop} : (p ↔ q) → p = q

--#check @propext2
--#check @propext

variable (p q r s t : Prop)
variable (P : Prop → Prop)

theorem L1 : (p ↔ q) → ((r ∧ p ∧ s → t) ↔ (r ∧ q ∧ s → t)) := by
  intro H
  rw [propext2 H]

theorem L2 : (p ↔ q) → (P p → P q) := by
  intro H1 H2
  rw [← propext2 H1]
  assumption

-- L2 is equivalent to propext
theorem L3 :
    (∀ (p q : Prop), (p ↔ q) → p = q)
    ↔
    (∀ (P : Prop → Prop) (p q : Prop), (p ↔ q) → (P p → P q)) := by
  constructor
  · intro H1 P p q H2 H3
    rw [← H1 p q H2]
    assumption
  · intro H1 p q H2
    exact H1 (fun z => p = z) p q H2 rfl
