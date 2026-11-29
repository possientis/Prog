import Env
import AExp
import BExp

-- The WHILE language: a deep embedding of statements.
inductive Stmt : Type
  | skip : Stmt
  | assign : String → AExp → Stmt
  | seq : Stmt → Stmt → Stmt
  | ite : BExp → Stmt → Stmt → Stmt
  | while : BExp → Stmt → Stmt

open Stmt

infixr:70 " ;; " => Stmt.seq
infix:80 " :== " => Stmt.assign
infixl:90 " :+: " => aPlus

-- Variables written by a statement.
def W : Stmt → set String
  | skip => ∅
  | (x :== _) => {x}
  | (e₁ ;; e₂) => W e₁ ∪ W e₂
  | Stmt.ite _ e₁ e₂ => W e₁ ∪ W e₂
  | Stmt.while _ e₁ => W e₁

-- Variables read by a statement.
def R : Stmt → set String
  | skip => ∅
  | (_ :== a) => ARead a
  | (e₁ ;; e₂) => R e₁ ∪ R e₂
  | Stmt.ite b e₁ e₂ => BRead b ∪ R e₁ ∪ R e₂
  | Stmt.while b e₁ => BRead b ∪ R e₁

-- Variables written or read by a statement.
def V (e : Stmt) : set String := W e ∪ R e
