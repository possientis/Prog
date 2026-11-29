namespace hidden1
inductive nat : Type
  | zero : nat
  | succ : nat → nat

open nat

--#check @nat.succ
--#check @nat.rec
--#check @nat.recOn

-- Structural recursion is the executable form of the original recursor use.
def add2 (m n : nat) : nat :=
  match n with
  | .zero => m
  | .succ n => nat.succ (add2 m n)

-- Retain the explicit recursor example, and verify the two definitions agree.
example (m n : nat) : add2 m n = nat.recOn n m (fun _ r => nat.succ r) := by
  induction n with
  | zero => rfl
  | succ n IH => exact congrArg nat.succ IH

end hidden1

open Nat

theorem L1 : ∀ (n : Nat), 0 + n = n :=
  fun n =>
    Nat.recOn n
      (show 0 + 0 = 0 from rfl)
      (fun m (IH : 0 + m = m) =>
        show 0 + succ m = succ m from
          calc
            0 + succ m = succ (0 + m) := rfl
            _ = succ m               := by rw [IH])

--#check L1

--#check Nat.add_succ

theorem L2 : ∀ (n : Nat), 0 + n = n :=
  fun n => Nat.recOn n rfl
    (fun (n : Nat) (p : 0 + n = n) => by rw [Nat.add_succ, p])

--#check L2

theorem L3 : ∀ (n : Nat), 0 + n = n :=
  fun n => Nat.recOn n rfl
    (fun n IH => by simp only [Nat.add_succ, IH])

--#check L3

theorem L4 : ∀ (m n p : Nat), (m + n) + p = m + (n + p) :=
  fun m n p => Nat.recOn p
    (by simp)
    (fun p IH => show (m + n) + succ p = m + (n + succ p) from
      calc
        (m + n) + succ p = succ ((m + n) + p) := rfl
        _ = succ (m + (n + p))                := by rw [IH]
        _ = m + succ (n + p)                  := rfl
        _ = m + (n + succ p)                  := rfl)

--#check L4

theorem L5 : ∀ (m n : Nat), succ m + n = succ (m + n) :=
  fun m n => Nat.recOn n
    (by rfl)
    (fun n IH => show succ m + succ n = succ (m + succ n) from
      calc
        succ m + succ n = succ (succ m + n) := rfl
        _ = succ (succ (m + n))             := by rw [IH]
        _ = succ (m + succ n)               := rfl)

--#check L5

theorem L6 : ∀ (m n : Nat), m + n = n + m :=
  fun m n => Nat.recOn n
    (by
      symm
      apply L1)
    (fun n IH =>
      show m + succ n = succ n + m from
        calc
          m + succ n = succ (m + n) := rfl
          _ = succ (n + m)          := by rw [IH]
          _ = succ n + m            := Eq.symm (L5 n m))

--#check L6
