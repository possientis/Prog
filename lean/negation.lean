theorem L1 : ∀ (p q : Prop), (p → q) → ¬q → ¬p :=
  fun p q (h : p → q) nq hp => nq (h hp)

--#check L1

theorem L1' : ∀ (p q : Prop), (p → q) → ¬q → ¬p :=
  fun p q (hpq : p → q) hnq =>
    fun hp : p =>
    show False from hnq (hpq hp)

--#check L1'


theorem L2 : ∀ (p q : Prop), p → ¬p → q :=
  fun p q (hp : p) hnp => show q from False.elim (hnp hp)

--#check L2

theorem L2' : ∀ (p q : Prop), p → ¬p → q :=
  fun p q (hp : p) hnp => show q from absurd hp hnp

--#check L2'

theorem L3 : ∀ (p q r : Prop), ¬p → q → (q → p) → r :=
  fun p q r (hnp : ¬p) (hq : q) hqp => show r from absurd (hqp hq) hnp

--#check L3
