import Stmt
import Reduce

open List
open Stmt

inductive ReducePar : List Stmt → Env → List Stmt → Env → Prop
| Step : ∀ (e₁ e₂:Stmt) (s₁ s₂:Env) (es : List Stmt),
    Reduce e₁ s₁ e₂ s₂ → ReducePar (e₁ :: es) s₁ (e₂ :: es) s₂
| Cons : ∀ (es₁ es₂:List Stmt) (s₁ s₂:Env) (e:Stmt),
    ReducePar es₁ s₁ es₂ s₂ → ReducePar (e :: es₁) s₁ (e :: es₂) s₂

def p₀ : Stmt := "x" :== aNum 42
def p₁ : Stmt := "x" :== aNum 99

