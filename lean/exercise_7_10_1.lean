namespace hidden

-- Structural equations retain the original primitive recursions while also
-- supporting Lean 4's executable code generation.
def prod (n : Nat) : Nat → Nat :=
  match n with
  | 0 => fun _ => 0
  | Nat.succ n => fun m => m + prod n m

def pred (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | Nat.succ n => n

def sub (n m : Nat) : Nat :=
  match m with
  | 0 => n
  | Nat.succ m => pred (sub n m)

def exp (n m : Nat) : Nat :=
  match m with
  | 0 => 1
  | Nat.succ m => n * exp n m

theorem one_prod : ∀ (n : Nat), prod 1 n = n :=
  fun n =>
    calc
      prod 1 n = n + prod 0 n := by rfl
      _ = n + 0 := by rfl
      _ = n := by rfl

open Nat

theorem prod_one : ∀ (n : Nat), prod n 1 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n IH =>
    calc
      prod (succ n) 1 = 1 + prod n 1 := by rfl
      _ = 1 + n := by rw [IH]
      _ = succ n := by simp [Nat.add_comm]

theorem add_prod : ∀ (n m p : Nat), prod (n + m) p = prod n p + prod m p := by
  intro n
  induction n with
  | zero =>
    intro m p
    calc
      prod (0 + m) p = prod m p := by rw [Nat.zero_add]
      _ = 0 + prod m p := by rw [Nat.zero_add]
      _ = prod 0 p + prod m p := by rfl
  | succ n IH =>
    intro m p
    calc
      prod (succ n + m) p = prod (succ (n + m)) p := by rw [Nat.succ_add]
      _ = p + prod (n + m) p := by rfl
      _ = p + (prod n p + prod m p) := by rw [IH]
      _ = (p + prod n p) + prod m p := by rw [Nat.add_assoc]
      _ = prod (succ n) p + prod m p := by rfl

theorem prod_assoc : ∀ (n m p : Nat), prod (prod n m) p = prod n (prod m p) := by
  intro n
  induction n with
  | zero =>
    intro m p
    calc
      prod (prod 0 m) p = prod 0 p := by rfl
      _ = 0 := by rfl
      _ = prod 0 (prod m p) := by rfl
  | succ n IH =>
    intro m p
    calc
      prod (prod (succ n) m) p = prod (m + prod n m) p := by rfl
      _ = prod m p + prod (prod n m) p := by rw [add_prod]
      _ = prod m p + prod n (prod m p) := by rw [IH]
      _ = prod (succ n) (prod m p) := by rfl

theorem prod_succ : ∀ (n m : Nat), prod n (succ m) = n + prod n m := by
  intro n
  induction n with
  | zero =>
    intro m
    calc
      prod 0 (succ m) = 0 := by rfl
      _ = 0 + 0 := by rfl
      _ = 0 + prod 0 m := by rfl
  | succ n IH =>
    intro m
    calc
      prod (succ n) (succ m) = succ m + prod n (succ m) := by rfl
      _ = succ m + (n + prod n m) := by rw [IH]
      _ = (succ m + n) + prod n m := by rw [Nat.add_assoc]
      _ = succ (m + n) + prod n m := by rw [Nat.succ_add]
      _ = (m + succ n) + prod n m := by rw [Nat.add_succ]
      _ = (succ n + m) + prod n m := by rw [Nat.add_comm m]
      _ = succ n + (m + prod n m) := by rw [Nat.add_assoc]
      _ = succ n + prod (succ n) m := by rfl

theorem zero_prod : ∀ (n : Nat), prod 0 n = 0 := fun _ => by rfl

theorem prod_zero : ∀ (n : Nat), prod n 0 = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n IH =>
    calc
      prod (succ n) 0 = 0 + prod n 0 := by rfl
      _ = 0 := by rw [IH, Nat.zero_add]

theorem prod_comm : ∀ (n m : Nat), prod n m = prod m n := by
  intro n
  induction n with
  | zero =>
    intro m
    calc
      prod 0 m = 0 := by rfl
      _ = prod m 0 := by rw [prod_zero]
  | succ n IH =>
    intro m
    calc
      prod (succ n) m = m + prod n m := by rfl
      _ = m + prod m n := by rw [IH]
      _ = prod m (succ n) := by rw [prod_succ]

--#check one_prod
--#check prod_one
--#check add_prod
--#check prod_assoc
--#check prod_succ
--#check prod_zero
--#check prod_comm

end hidden
