variable (f : Nat → Nat)
variable (H : ∀ (n : Nat), f n ≤ f (n+1))

include H

example : f 0 ≤ f 3 :=
  have : f 0 ≤ f 1 := H 0
  have : f 0 ≤ f 2 := Nat.le_trans this (H 1)
  show f 0 ≤ f 3 from Nat.le_trans this (H 2)

example : f 0 ≤ f 3 :=
  have : f 0 ≤ f 1 := H 0
  have : f 0 ≤ f 2 := Nat.le_trans (by assumption) (H 1)
  show f 0 ≤ f 3 from Nat.le_trans (by assumption) (H 2)

example : f 0 ≥ f 1 → f 1 ≥ f 2 → f 0 = f 2 :=
  fun (this : f 1 ≤ f 0) (this : f 2 ≤ f 1) =>
  show f 0 = f 2 from
  have : f 2 ≤ f 0 := Nat.le_trans this ‹f 1 ≤ f 0› -- \f< and \f>
  have : f 0 ≤ f 2 := Nat.le_trans (H 0) (H 1)
  show f 0 = f 2 from
  Nat.le_antisymm ‹f 0 ≤ f 2› ‹f 2 ≤ f 0›

example : f 0 ≤ f 3 :=
  have : f 0 ≤ f 1 := H 0
  have : f 1 ≤ f 2 := H 1
  have : f 2 ≤ f 3 := H 2
  show f 0 ≤ f 3 from
    Nat.le_trans ‹f 0 ≤ f 1› (Nat.le_trans ‹f 1 ≤ f 2› ‹f 2 ≤ f 3›)
