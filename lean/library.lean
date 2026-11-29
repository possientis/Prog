import Init.Grind.Ring.Field

open Nat

#check succ_ne_zero
#check @Nat.mul_zero
#check @Nat.mul_one
-- Lean 4's Nat.sub_add_comm states the same conditional truncated-subtraction
-- law in the opposite equality orientation.
#check @Nat.sub_add_comm
#check @Nat.le_iff_lt_or_eq

-- Generic algebraic inspection uses the full core algebra classes.
#check @Lean.Grind.AddCommGroup.neg_neg
#check Nat.pred_succ

#check @lt_of_succ_le
#check @Nat.lt_of_succ_le
#check @Nat.lt_of_not_ge
#check @Std.lt_of_le_of_ne
#check @Nat.add_lt_add_of_lt_of_le
#check @Nat.add_le_add_left
#check @Nat.add_le_add_right

-- The old mul_inv_self / neg_add_self APIs are cancellation laws here.
#check @Lean.Grind.Field.mul_inv_cancel
#check @Lean.Grind.Ring.neg_add_cancel

#check @Prod.mk
#check @Prod.fst
#check @Prod.snd
#check @Prod.rec
#check @Nat.rec

#check @And.intro
#check @And.elim
#check @And.left
#check @And.right

#check @Or.inl
#check @Or.inr
#check @Or.elim

#check @Exists.intro
#check @Exists.elim

#check @Eq.refl
#check @Eq.subst
