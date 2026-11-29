import Lean

structure Point (α : Type) where
  mk ::
  x : α
  y : α

--#check Point
--#check @Point.recOn
--#check @Point.x
--#check @Point.y

-- Lean 3's `#print prefix Point`: enumerate declarations in that namespace.
--run_elab do for (name, _) in (← Lean.getEnv).constants.toList do if (`Point).isPrefixOf name then Lean.logInfo m!"{name}"

--#reduce Point.x (Point.mk 10 20)
--#reduce Point.y (Point.mk 10 20)

open Point

example (α : Type) (a b : α) : x (mk a b) = a := rfl
example (α : Type) (a b : α) : x {x := a, y := b} = a := rfl

example (α : Type) (a b : α) : y (mk a b) = b := rfl
example (α : Type) (a b : α) : y {x := a, y := b} = b := rfl

def p : Point Nat := {x := 10, y := 20} -- mk 10 20

--#check p.x
--#reduce p.x
--#reduce p.y

-- Keep the custom product (and its projection names), distinct from Lean's Prod.
namespace hidden
structure Prod (α : Type) (β : Type) : Type where
  pr₁ : α
  pr₂ : β
end hidden

--#check @hidden.Prod.mk

namespace Point

def add (p q : Point Nat) : Point Nat := {x := p.x + q.x, y := p.y + q.y}

end Point

--#check Point.add

def q : Point Nat := { x := 15, y := 20}

--#reduce p.add q

open Point

--#reduce add p q

def Point.smul (n : Nat) (p : Point Nat) : Point Nat := {x := n * p.x, y := n * p.y}

--#reduce p.smul 3

--#check @List.map

def xs : List Nat := [1, 2, 3]
def f  : Nat → Nat := fun n => n * n

--#reduce xs.map f
--#reduce List.map f xs
--#eval xs.map f
--#eval List.map f xs

--3 ways of making things polymorphic over universe level
universe u
structure Point1 (α : Type u) : Type u where
  mk ::
  x : α
  y : α

structure Point2.{v} (α : Type v) where
  mk ::
  x : α
  y : α

structure Point3 (α : Type _) where
  mk ::
  x : α
  y : α

--#check @Point1
--#check @Point2
--#check @Point3

-- An explicitly raised result universe: Type 0 = Sort 1, while Prop = Sort 0.
-- Type (max 1 v) is therefore not needed merely to rule out Prop.
structure Prod1.{v} (α : Type v) (β : Type v) : Type (max 1 v) where
  mk ::
  pr1 : α
  pr2 : β

set_option pp.universes true -- forces Lean to display universes
--#check @Prod1.mk

-- using anonymous constructor
structure Prod2.{v} (α : Type v) (β : Type v) : Type (max 1 v) where
  pr1 : α
  pr2 : β

example : Prod2 Nat Nat := ⟨1,2⟩

--#check (⟨1,2⟩ : Prod2 Nat Nat)
