theorem L1 : ∀ (p q : Prop), p ∧ q ↔ q ∧ p :=
  fun p q => Iff.intro
    (fun (hpq : p ∧ q) => ⟨hpq.right, hpq.left⟩)
    (fun (hqp : q ∧ p) => ⟨hqp.right, hqp.left⟩)

--#check L1

theorem L1' : ∀ (p q : Prop), p ∧ q ↔ q ∧ p :=
  fun p q => Iff.intro
    (fun h : p ∧ q => show q ∧ p from ⟨h.right, h.left⟩)
    (fun h : q ∧ p => show p ∧ q from ⟨h.right, h.left⟩)

--#check L1'
