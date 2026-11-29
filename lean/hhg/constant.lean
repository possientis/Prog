-- Lean 4 uses `axiom` for the old `constant` declarations.
axiom a : Int
axiom b : Int
axiom f : Int → Int
axiom g : Int → Int → Int

--#check fun x : Int => g (f (g a x)) (g x b)
--#check fun x => g (f (g a x)) (g x b)

axiom Trool : Type
axiom Trool.true : Trool
axiom Trool.false : Trool
axiom Trool.maybe : Trool
