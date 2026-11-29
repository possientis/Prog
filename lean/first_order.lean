theorem L1 : ∀ (α : Type) (p q : α → Prop),
    (∀ (x : α), p x ∧ q x) → ∀ (y : α), p y :=
  fun α p q (H : ∀ (x : α), p x ∧ q x) y => show p y from (H y).left

--#check L1

theorem L2 : ∀ (α : Type) (p q : α → Prop),
    (∀ (x : α), p x ∧ q x) → ∀ (y : α), p y :=
  fun α p q (H : ∀ (x : α), p x ∧ q x) y => show p y from
    (H y).left

--#check L2
