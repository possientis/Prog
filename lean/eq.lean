--#check Eq.refl
--#check Eq.symm
--#check Eq.trans

namespace hidden

universe u

--#check @Eq.refl.{u}
--#check @Eq.symm.{u}
--#check @Eq.trans.{u}


theorem L1 : 2 + 3 = 5 :=
  Eq.refl _

--#check L1

theorem L2 : 2 + 3 = 5 := rfl

--#check L2

theorem L3 : ∀ (α : Type u) (a b : α)(p : α → Prop), a = b → p a → p b
:= fun α a b (p : α → Prop) (q : a = b) (H : p a) => Eq.subst q H

--#check L3

theorem L4 : ∀ (α : Type u) (a b : α)(p : α → Prop), a = b → p a → p b
:= fun α a b (p : α → Prop) (q : a = b) (H : p a) => q ▸ H -- \t

--#check L4

theorem cong : ∀ {α β : Type u} {x y : α} (f : α → β), x = y → f x = f y
:= fun {α β} {x y} (f : α → β) (p : x = y) => p ▸ (show f x = f x from rfl)

--#check @cong


theorem L5 : ∀ {α β : Type u} {f g : α → β} (x : α) , f = g → f x = g x :=
by
  intro α β f g x p
  rw [p]

--#check L5

theorem L6 : ∀ {α β : Type u} {f g : α → β} (x y : α), f = g → x = y → f x = g y :=
by
  intro α β f g x y H1 H2
  rw [H1]
  rw [H2]

--#check L6

--#check @congrArg -- same as cong
--#check @congrFun
--#check @congr

-- Lean core exposes these arithmetic inspections for Int (not Lean 3's generic algebra API).
--#check @Int.add_zero
--#check @Int.zero_add
--#check @Int.mul_one
--#check @Int.one_mul
--#check @Int.add_left_neg
--#check @Int.add_right_neg
--#check @Int.sub_self
--#check @Int.add_comm
--#check @Int.add_assoc
--#check @Int.mul_comm
--#check @Int.mul_assoc
--#check @Int.mul_add
--#check @Int.mul_add
--#check @Int.add_mul
--#check @Int.add_mul
--#check @Int.mul_sub
--#check @Int.sub_mul


theorem L7 : forall (x y z : Int), x * (y + z) = x * y + x * z
:= fun x y z => Int.mul_add x y z

--#check L7

end hidden









