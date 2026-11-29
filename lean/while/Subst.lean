import Env
import AExp

def Pred : Type := Env → Prop

def subst (x : String) (a : AExp) (p : Pred) : Pred :=
  fun s => p (bindVar x a s)
