universe u

open Nat

inductive Vec (α : Type u) : Nat → Type u
| nil : Vec α 0
| cons {n : Nat} (x : α) (xs : Vec α n) : Vec α (succ n)


inductive eq' (α : Sort u) (a : α) : α → Prop
| refl : eq' α a a

--#check @Eq.recOn
--#check @Eq.rec

theorem L1 : ∀ (α : Type u) (a b : α) (p : α → Prop), a = b → p a → p b :=
  fun α (a b : α) (p : α → Prop) (E : a = b) (H : p a) => Eq.recOn E H

--#check L1

theorem subst {α : Type u} {a b : α} (p : α → Prop)(E : a = b) (H:p a) : p b :=
  Eq.recOn E H

--#check @subst
--#check @Eq.refl

def P {α : Type u} (a : α) (x : α) : Prop := x = a

theorem symm2 {α : Type u} {a b : α} (E:a = b) : b = a :=
  @subst α a b (fun (x:α) => x = a) E (Eq.refl a)

theorem trans2 {α : Type u} (a b c : α) (Eab : a = b) (Ebc : b = c) : a = c :=
  @subst α b c (fun x => a = x) Ebc Eab

theorem congr2 {α β : Type u} {a b : α} (f : α → β) (E : a = b) : f a = f b :=
  @subst α a b (fun x => f a = f x) E (Eq.refl (f a))

open Vec

local infixr:67 (priority := high) " :: " => cons

--#check @Vec.casesOn

def tail_aux {α : Type u} {n m : Nat} (v : Vec α m) :
  m = n + 1 → Vec α n :=
    Vec.casesOn (motive := fun m _ => m = n + 1 → Vec α n) v
      (by intro H; cases H)
      (by
        intro m x w H
        have h : m = n := Nat.succ.inj H
        cases h
        exact w)

def tail1 {α : Type u} {n : Nat} (v : Vec α (n+1)) : Vec α n := tail_aux v rfl

--#check @Nat.noConfusion

def head {α : Type u} : ∀ {n : Nat}, Vec α (n + 1) → α
| _, (x :: _xs) => x

def tail {α : Type u} : ∀ {n : Nat}, Vec α (n + 1) → Vec α n
| _, (_x :: xs) => xs


theorem eta : ∀ {α : Type u} {n : Nat} (vs : Vec α (n + 1)), head vs :: tail vs = vs := by
  intro α n vs
  cases vs with
  | cons v vs => rfl

def map2 {α β γ : Type u} (f : α → β → γ) : ∀ {n : Nat}, Vec α n → Vec β n → Vec γ n
| 0, nil, nil => nil
| (_n + 1), (a :: as), (b :: bs) => f a b :: map2 f as bs


def zip {α β : Type u} : ∀ {n : Nat}, Vec α n → Vec β n → Vec (α × β) n
| 0, nil, nil => nil
| (_n + 1), (a :: as), (b :: bs) => (a, b) :: zip as bs

--#print map2
--#print map2.eq_def -- equation-compiler output (formerly map2._main)


def map {α β : Type u} (f : α → β) : ∀ {n : Nat}, Vec α n → Vec β n
| 0, nil => nil
| (_n + 1), (x :: xs) => f x :: map f xs

--#print map
--#print map.eq_def
--#check @map.eq_def

/- How do we do this? (The recursor exercise is intentionally unfinished.)
def map1 : ∀ {α β : Type u}, (α → β) → ∀ {n : Nat}, Vec α n → Vec β n :=
  fun (α β:Type u) (f:α → β) => Nat.rec
    (fun (_:Vec α 0) => _)
    _
-/
--#check @Nat.rec
--#check @Nat.recOn
--#check @Nat.brecOn
