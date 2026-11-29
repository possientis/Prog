-- Keep explicit, sometimes unused pattern names for the teaching examples.
set_option linter.unusedVariables false

open Nat

def sub1 : Nat → Nat
| zero => zero
| (succ x) => x


def is_zero : Nat → Prop
| zero => True
| (succ x) => False


example : sub1 0 = 0 := rfl
example (n : Nat) : sub1 (succ n) = n := rfl

example : is_zero 0 = True := rfl
example (n : Nat) : is_zero (succ n) = False := rfl


example : sub1 7 = 6 := rfl
example (n : Nat) : ¬ is_zero (n + 3) := by simp [is_zero]

def sub1' : Nat → Nat
| 0 => 0
| (n+1) => n

universe u v
variable {α : Type u} {β : Type v}

def swap : α × β → β × α
| (x,y) => (y,x)

def foo : Nat × Nat → Nat
| (m,n) => m + n

def bar : Option Nat → Nat
| (some n) => n + 1
| none => 0

def nbot : Bool → Bool
| true => false
| false => true

theorem bnot_invol : ∀ (b : Bool), Bool.not (Bool.not b) = b
| true => rfl
| false => rfl

example (p q:Prop) : p ∧ q → q ∧ p
| ⟨x,y⟩ => ⟨y,x⟩

open Or

example (p q:Prop) : p ∨ q → q ∨ p
| (inl x) => inr x
| (inr y) => inl y

open Nat

def sub2 : Nat → Nat
| zero => 0
| (succ zero) => 0
| (succ (succ x)) => x

def sub2' : Nat → Nat
| 0 => 0
| 1 => 0
| (x + 2) => x

example : ∀ (n : Nat), sub2 n = sub2' n
| 0 => rfl
| 1 => rfl
| (n+2) => rfl

--#print sub2
--#print sub2.eq_def -- equation-compiler output (formerly _main)

example {α : Type u} (p q: α → Prop) : (∃ x, p x ∨ q x) → (∃ x, p x) ∨ (∃ x, q x)
| ⟨x,(inl px)⟩ => inl ⟨x,px⟩
| ⟨x,(inr qx)⟩ => inr ⟨x,qx⟩

def foo2 : Nat × Nat → Nat
| (0,n) => 0
| (m+1,0) => 1
| (m+1,n+1) => 2


def foo3 : Nat → Nat → Nat
| 0, n => 0
| (m + 1), 0 => 1
| (m + 1), (n + 1) => 2

def bar2 : List Nat → List Nat → Nat
| [], [] => 0
| (x :: xs), [] => x
| [], (y :: ys) => y
| (x :: xs), (y :: ys) => x + y


def band2 : Bool → Bool → Bool
| true, b => b
| false, _ => false

def bor2 : Bool → Bool → Bool
| false, b => b
| true, _ => true


def cond2 {a : Type u} : Bool → a → a → a
| true, x, _ => x
| false, _, y => y

def tail1 {α : Type u} : List α → List α
| [] => []
| (x :: xs) => xs


def tail2 : ∀ {α : Type u}, List α → List α
| α, [] => []
| α, (x :: xs) => xs


theorem tail_same : ∀ (α : Type u) (xs : List α), tail1 xs = tail2 xs
| α, [] => rfl
| α, (x :: xs) => rfl

theorem tail_same2 {α : Type u} : ∀ (xs : List α), tail1 xs = tail2 xs
| [] => rfl
| (x :: xs) => rfl

theorem tail_same3 {α : Type u} : ∀ (xs : List α), tail1 xs = tail2 xs
| [] => rfl
| (x :: xs) => rfl

theorem tail_same4 : ∀ (α : Type u) (xs : List α), tail1 xs = tail2 xs
| α, [] => rfl
| α, (x :: xs) => rfl

theorem tail_same5 : ∀ (α : Type u) (xs : List α), tail1 xs = tail2 xs
| α, [] => rfl
| α, (x :: xs) => rfl

--#check @tail_same
--#check @tail_same2
--#check @tail_same3
--#check @tail_same4
--#check @tail_same5


theorem L1 : @tail_same3 = @tail_same4 := rfl

--#check L1

-- overallping pattern
def foo4 : Nat → Nat → Nat
| 0, n => 0
| m, 0 => 1
| m, n => 2


example : foo4 0 0 = 0 := rfl
example : ∀ (n:Nat), foo4 0 (n + 1) = 0 := fun n => rfl
example : ∀ (n:Nat), foo4 (n+1) 0 = 1 := fun n => rfl
example : ∀ (n m:Nat), foo4 (n+1) (m+1) = 2 := fun n m => rfl

-- overallping pattern
def foo5 : Nat → Nat → Nat
| 0, _ => 0
| _, 0 => 1
| _, _ => 2


-- arbitrary is not a random value
def foo6 : Nat → Nat → Nat
| 0, _ => 1
| _, 0 => 2
| _, _ => (default : Nat)

variable (a b : Nat)

example : foo6 0 0 = 1 := rfl

example : foo6 0 (a + 1) = 1 := rfl

example : foo6 (a + 1) 0 = 2 := rfl

example : foo6 (a + 1) (b + 1) = (default : Nat) := rfl

--#check (default : Nat)

--#reduce (default : Nat)


-- Option a
def foo7 : Nat → Nat → Option Nat
| 0, _ => some 1
| _, 0 => some 2
| _, _ => none

example : foo7 0 0 = some 1 := rfl

example : foo7 0 (a + 1) = some 1 := rfl

example : foo7 (a + 1) 0 = some 2 := rfl

example : foo7 (a + 1) (b + 1) = none := rfl


-- can tell whether pattern match is complete Or not
def foo8 : Nat → List Nat → Bool → Nat
| 0, _, false => 0
| 0, (b :: _), _ => b
| 0, [], true => 7
| (a+1), [], false => a
| (a+1), [], true => a + 1
| (a+1), (b :: _), _ => a + b


def foo9 : Char → Nat
| 'A' => 1
| 'B' => 2
| _ => 3


--#check foo9
--#print foo9.eq_def -- equation-compiler output (formerly _main)

def add2 : Nat → Nat → Nat
| n, 0 => n
| n, (succ m) => succ (add2 n m)


-- Prefer the local arithmetic notation; parentheses avoid the built-in Sum parser.
local infixr:30 (priority := high) " ⊕ " => add2


theorem add_zero2 : ∀ (n : Nat), (n ⊕ 0) = n := fun n => rfl
theorem add_succ2 : ∀ (n m : Nat), (n ⊕ (succ m)) = succ (n ⊕ m) := fun n m => rfl

--#check @congrArg

theorem zero_add2 : ∀ (n : Nat), (0 ⊕ n) = n
| 0 => rfl
| (succ n) => congrArg succ (zero_add2 _)


theorem zero_add3 : ∀ (n : Nat), (0 ⊕ n) = n :=
  fun n => by
    induction n with
    | zero => rfl
    | succ n IH =>
      calc
        (0 ⊕ (succ n)) = succ (0 ⊕ n) := rfl
        _ = succ n := by rw [IH]

def mul2 : Nat → Nat → Nat
| n, 0 => 0
| n, (succ m) => n + mul2 n m


def fib : Nat → Nat
| 0 => 1
| 1 => 1
| (n+2) => fib (n+1) + fib n

example : fib 0 = 1 := rfl

example : fib 1 = 1 := rfl

example (n:Nat) : fib (n+2) = fib (n+1) + fib n := rfl

example : fib 7 = 21 := rfl

example : fib 7 = 21 :=
  by
    dsimp [fib] <;> rfl


variable (C : Nat → Type)

--#check (@Nat.below C)

--#reduce (@Nat.below C 3)

--#check (@Nat.brecOn C)


def append2 {α : Type} :  List α → List α → List α
| [], ys => ys
| (x :: xs), ys => x :: append2 xs ys


example : append2 [(1:Nat),2,3] [4,5] = [1,2,3,4,5] := rfl

example : append2 [(1:Nat),2,3] [4,5] = [1,2,3,4,5] :=
  by
    dsimp [append2] <;> rfl


def list_add.{l} {α : Type l} [Add α] : List α → List α → List α
| [], _ => []
| _, [] => []
| (x :: xs), (y :: ys) => (x + y) :: list_add xs ys


--#reduce list_add [1,2,3] [4,5,6,6,9,10]
--#eval list_add [1,2,3] [4,5,6,6,9,10]