theorem L1 : ∀ (p q : Prop), p → p ∨ q :=
  fun p q (hp : p) => Or.intro_left q hp

--#check L1

theorem L2 : ∀ (p q : Prop), q → p ∨ q :=
  fun p q (hq : q) => Or.intro_right p hq

--#check L2

--#check Or.elim -- Either a b -> (a -> c) -> (b -> c) -> c

theorem L3 : ∀ (p q : Prop), p ∨ q → q ∨ p :=
  fun p q (h : p ∨ q) => Or.elim h (Or.intro_right q) (Or.intro_left p)

--#check L3


theorem L3' : ∀ (p q : Prop), p ∨ q → q ∨ p :=
  fun p q (h : p ∨ q) => Or.elim h
    (fun hp : p => show q ∨ p from Or.intro_right q hp)
    (fun hq : q => show q ∨ p from Or.intro_left p hq)

--#check L3'

theorem L4 : ∀ (p q : Prop), p ∨ q → q ∨ p :=
  fun p q (h : p ∨ q) => Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)

--#check L4


theorem L4' : ∀ (p q : Prop), p ∨ q → q ∨ p :=
  fun p q (h : p ∨ q) => h.elim (fun hp => Or.inr hp) (fun hq => Or.inl hq)

--#check L4'
