inductive WeekDay : Type
| Sunday    : WeekDay
| Monday    : WeekDay
| Tuesday   : WeekDay
| Wednesday : WeekDay
| Thursday  : WeekDay
| Friday    : WeekDay
| Saturday  : WeekDay

--#check @WeekDay.Sunday

open WeekDay

--#check @Sunday
--#check @WeekDay.rec
--#check @WeekDay.recOn

-- Recursor-based definitions remain reducible with #reduce; Lean 4's code
-- generator does not compile these recursors, so they are noncomputable.
noncomputable def numberOfDay1 (d : WeekDay) : Nat := WeekDay.recOn d 1 2 3 4 5 6 7
noncomputable def numberOfDay2 (d : WeekDay) : Nat := WeekDay.rec 1 2 3 4 5 6 7 d
noncomputable def numberOfDay3 (d : WeekDay) : Nat := WeekDay.casesOn d 1 2 3 4 5 6 7

--#reduce numberOfDay1 Sunday
--#reduce numberOfDay1 Monday
--#reduce numberOfDay2 Sunday
--#reduce numberOfDay2 Monday
--#reduce numberOfDay3 Tuesday
--#reduce numberOfDay3 Wednesday

noncomputable def next (d : WeekDay) : WeekDay := WeekDay.casesOn d
  Monday
  Tuesday
  Wednesday
  Thursday
  Friday
  Saturday
  Sunday

noncomputable def previous (d : WeekDay) : WeekDay := WeekDay.casesOn d
  Saturday
  Sunday
  Monday
  Tuesday
  Wednesday
  Thursday
  Friday

--#reduce (next (next Tuesday))
--#reduce (next (previous Tuesday))

theorem L1 : ∀ (d : WeekDay), next (previous d) = d :=
  fun d => WeekDay.casesOn d
    (show next (previous Sunday)     = Sunday     from rfl)
    (show next (previous Monday)     = Monday     from rfl)
    (show next (previous Tuesday)    = Tuesday    from rfl)
    (show next (previous Wednesday)  = Wednesday  from rfl)
    (show next (previous Thursday)   = Thursday   from rfl)
    (show next (previous Friday)     = Friday     from rfl)
    (show next (previous Saturday)   = Saturday   from rfl)

--#check L1

theorem L2 : ∀ (d : WeekDay), next (previous d) = d :=
  fun d => by
    apply WeekDay.casesOn (motive := fun d => next (previous d) = d) d <;> rfl

--#check L2

namespace hidden1

universe u v

inductive prod (α : Type u) (β : Type v)
| mk : α → β → prod α β

--#check @prod
--#check @prod.mk

inductive sum (α : Type u) (β : Type v)
| inl : α → sum α β
| inr : β → sum α β

end hidden1

namespace hidden2
universe u v

noncomputable def fst {α : Type u} {β : Type v} (p : α × β) : α :=
  Prod.recOn p (fun a _b => a)

noncomputable def snd {α : Type u} {β : Type v} (p : α × β) : β :=
  Prod.recOn p (fun _a b => b)

end hidden2

noncomputable def prod_example (p : Bool × Nat) : Nat :=
  Prod.recOn p (fun b n => cond b (2*n) (2*n + 1))

--#reduce prod_example (true,3)
--#reduce prod_example (false,3)

def sum_example (s : Nat ⊕ Nat) : Nat :=
  Sum.casesOn s (fun n => 2 * n) (fun n => 2 * n + 1)

--#reduce sum_example (Sum.inl 3)
--#reduce sum_example (Sum.inr 3)
--#check @Sum.inl
--#check @Sum.inr

namespace hidden3

  universe u v

  inductive prod (α : Type u) (β : Type v)
  | mk (fst : α) (snd : β) : prod α β

  --#check @prod.mk
  -- Lean 4 inductives do not generate projections from constructor labels.
  def prod.fst {α : Type u} {β : Type v} : prod α β → α
    | .mk a _ => a
  def prod.snd {α : Type u} {β : Type v} : prod α β → β
    | .mk _ b => b
  --#check @prod.fst
  --#check @prod.snd
end hidden3

namespace hidden4
  structure prod1 (α β : Type) where
    mk ::
    fst : α
    snd : β

  --#check @prod1.mk
  --#check @prod1.fst
  --#check @prod1.snd

end hidden4

structure color where
  red : Nat
  green : Nat
  blue : Nat

def yellow := color.mk 255 255 0

--#reduce color.red yellow
--#reduce color.green yellow
--#reduce color.blue yellow

namespace hidden5
universe u v

inductive sigma {α : Type u} (β : α → Type v)
| dpair : (a : α) → β a → sigma β

inductive option (α : Type u)
| none : option α
| some : α → option α

inductive inhabited (α : Type u) : Prop
| mk : α → inhabited α

--#check @inhabited
end hidden5

namespace hidden6

inductive false : Prop

inductive true : Prop
| intro : true

inductive and (a b : Prop) : Prop
| intro : a → b → and a b

inductive or (a b : Prop) : Prop
| intro_left  : a → or a b
| intro_right : b → or a b

universe u
inductive Exists {α : Type u} (p : α → Prop) : Prop
| intro : ∀ (a : α), p a → Exists p

theorem exists.intro : ∀ (α : Type u) (p : α → Prop) (a : α), p a → Exists p := @Exists.intro

inductive subtype {α : Type u} (p : α → Prop)
| mk : (x : α) → p x → subtype p

structure subtype2 {α : Sort u} (p : α → Prop) where
  val : α
  property : p val

variable {α : Type u} (p : α → Prop)

--#check subtype p
--#check subtype2 p
--#check { x : α // p x }

end hidden6

inductive foo : Type
| bar1 : Nat → Nat → foo
| bar2 : Nat → Nat → Nat → foo

--#check @foo

def silly1 (x : foo) : Nat := by
  cases x with
  | bar1 a b => exact a + b
  | bar2 c d e => exact c + d + e

--#check @silly1

open foo

def silly2 (x : foo) : Nat := by
  cases x
  case bar1 a b => exact b
  case bar2 c d e => exact e

--#check @silly2

def silly3 (x : foo) : Nat := by
  cases x
  case bar2 c d e => exact e
  case bar1 a b => exact b

--#check @silly3

open Nat

variable (p : Nat → Prop)

theorem L3 : p 0 → (∀ n, p (succ n)) → ∀ (m k : Nat), p (m + 3 * k) :=
  fun hz hs m k => by
    cases m + 3 * k with
    | zero => exact hz
    | succ n => apply hs

--#check L3

theorem L4 : p 0 → (∀ n, p (succ n)) → ∀ (m k : Nat), p (m + 3 * k) :=
  fun hz hs m k => by
    generalize m + 3 * k = n
    cases n with
    | zero => exact hz
    | succ n => apply hs

--#check L4

theorem L5 : ∀ (p : Prop) (m n : Nat), (m < n → p) → (m ≥ n → p) → p :=
  fun p m n H1 H2 => by
    cases Nat.lt_or_ge m n with
    | inl H => apply H1; assumption
    | inr H => apply H2; assumption

--#check L5

theorem L6 : ∀ (p : Prop) (m n : Nat), (m < n → p) → (m ≥ n → p) → p :=
  fun p m n H1 H2 => by
    have H : m < n ∨ m ≥ n := by apply Nat.lt_or_ge
    cases H with
    | inl H => apply H1; assumption
    | inr H => apply H2; assumption

--#check L6
--#check @Nat.sub_self

theorem L7 : ∀ (m n : Nat), m - n = 0 ∨ m ≠ n :=
  fun m n => by
    cases Decidable.em (m = n) with
    | inl H => rw [H]; left; apply Nat.sub_self
    | inr H => right; assumption

--#check L7

def f (m k : Nat) : Nat := by
  cases m - k with  -- hmmmm
  | zero => exact 3 -- ≤ 0 it seems
  | succ n => exact 7 -- > 0 it seems

example : f 5 5 = 3 := rfl
example : f 5 7 = 3 := rfl
example : f 10 2 = 7 := rfl

theorem L8 : ∀ (n : Nat), 0 + n = n :=
  fun n => by
    induction n with
    | zero => rfl
    | succ n IH => simp

theorem L9 : ∀ (m n : Nat), succ m + n = succ (m + n) :=
  fun m n => by
    induction n with
    | zero =>
      calc
        succ m + 0 = succ m := rfl
        _ = succ (m + 0) := rfl
    | succ n IH =>
      calc
        succ m + succ n = succ (succ m + n) := by rfl
        _ = succ (succ (m + n)) := by rw [IH]
        _ = succ (m + succ n) := by rfl

--#check L9
--#check @Nat.zero_add

theorem L10 : ∀ (m n : Nat), m + n = n + m :=
  fun m n => by
    induction n with
    | zero =>
      calc
        m + 0 = m := by rfl
        _ = 0 + m := by symm; apply Nat.zero_add
    | succ n IH =>
      calc
        m + succ n = succ (m + n) := by rfl
        _ = succ (n + m) := by rw [IH]
        _ = succ n + m := by symm; apply L9

--#check L10

theorem L11 : ∀ (n : Nat), 0 + n = n :=
  fun n => by induction n <;> simp only [*, Nat.add_zero, Nat.add_succ]

--#check L11

theorem L12 : ∀ (m n p : Nat), (m + n) + p = m + (n + p) :=
  fun m n p => by
    induction p with
    | zero =>
      calc
        (m + n) + 0 = m + n := by rfl
        _ = m + (n + 0) := by rfl
    | succ p IH =>
      calc
        (m + n) + succ p = succ ((m + n) + p) := by rfl
        _ = succ (m + (n + p)) := by rw [IH]
        _ = m + succ (n + p) := by rfl
        _ = m + (n + succ p) := by rfl

--#check L12

theorem L13 : ∀ (m n p : Nat), succ (succ m) = succ (succ n) → n + p = m + p :=
  fun m n p H => by
    injection H with H'
    injection H' with H
    rw [H]

--#check L13

theorem L14 : ∀ (m n p : Nat), succ (succ m) = succ (succ n) → n + p = m + p :=
  fun m n p H => by
    injections H1 H2
    rw [H2]

--#check L14

theorem L15 : ∀ (m n p : Nat), succ (succ m) = succ (succ n) → n + p = m + p :=
  fun m n p H => by injections; simp_all

--#check L15

theorem L16 : ∀ (m n : Nat), succ m = 0 → n = n + 7 :=
  fun m n H => by injections

--#check L16

theorem L17 : ∀ (m n : Nat), succ m = 0 → n = n + 7 :=
  fun m n H => by contradiction

--#check L17

theorem L18 : 7 = 4 → False :=
  fun H => by
    repeat first | injection H with H | injection H

--#check L18
