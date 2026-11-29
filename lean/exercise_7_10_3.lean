inductive Expr : Type
  | Const : Nat → Expr
  | Var   : Nat → Expr
  | Plus  : Expr → Expr → Expr
  | Times : Expr → Expr → Expr

open Expr

def Env : Type := Nat → Nat

-- The same recursion as Expr.recOn, written structurally for code generation.
def eval (env : Env) (e : Expr) : Nat :=
  match e with
  | Const n => n
  | Var n => env n
  | Plus e1 e2 => eval env e1 + eval env e2
  | Times e1 e2 => eval env e1 * eval env e2

def env : Env := fun n => n

theorem L1 : eval env (Const 45) = 45 := rfl
theorem L2 : eval env (Var 34) = 34 := rfl
theorem L3 : eval env (Plus (Const 5) (Var 6)) = 11 := rfl
theorem L4 : eval env (Times (Const 5) (Const 6)) = 30 := rfl
