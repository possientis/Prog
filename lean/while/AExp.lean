import Env

-- Shallow embedding for arithmetic expressions.
def AExp : Type := Env → Nat

def bindVar (x : String) (n : AExp) (s : Env) : Env :=
  fun v => if v = x then n s else s v

def aNum (n : Nat) : AExp := fun _ => n
def aVar (x : String) : AExp := fun s => s x
def x : AExp := aVar "x"
def y : AExp := aVar "y"
def z : AExp := aVar "z"

def aPlus (m n : AExp) : AExp := fun s => m s + n s

-- A variable is read iff rebinding it can change the expression's value.
def ARead (a : AExp) : set String :=
  fun x => ∃ (s : Env) (n : Nat), a (bindVar x (aNum n) s) ≠ a s
