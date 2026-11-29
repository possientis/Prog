namespace hidden

class inhabited (α : Type _) where
  default : α

-- syntactic sugar for
@[class] structure inhabited2 (α : Type _) where
  default : α

instance Prop_inhabited : inhabited Prop :=
  inhabited.mk True

instance Prop_inhabited2 : inhabited Prop :=
  { default := True }

instance Prop_inhabited3 : inhabited Prop :=
  ⟨True⟩

instance bool_inhabited : inhabited Bool :=
  { default := true }

instance nat_inhabited : inhabited Nat :=
  { default := 0 }

instance unit_inhabited : inhabited Unit :=
  { default := () }

def default (α : Type _) [s : inhabited α] : α :=
  @inhabited.default α s

def defaul2 (α : Type _) [inhabited α] : α :=
  inhabited.default (α := α)

--#check default Prop
--#reduce default Prop

instance prod_inhabited {α : Type _} {β : Type _} [inhabited α] [inhabited β] : inhabited (α × β) :=
  { default := (default α, default β) }

--#reduce default (Prop × Bool)

instance fun_inhabited (α : Type _) {β : Type _} [inhabited β] : inhabited (α → β) :=
  { default := fun _ => default β }

--#reduce default (Nat → Nat)

universe u

-- just a structure
class has_add (α : Type u) where
  mk ::
  add : α → α → α

def add {α : Type u} [has_add α] : α → α → α := has_add.add

-- Prefer the teaching class locally over Lean's built-in addition notation.
local infixl:65 (priority := high) " + " => add

instance add_nat : has_add Nat :=
  { add := Nat.add }

instance add_prod {α β : Type u} [has_add α] [has_add β] : has_add (α × β) :=
  { add := fun ⟨x₁,x₂⟩ ⟨y₁,y₂⟩ => (x₁ + y₁, x₂ + y₂) }

instance add_fun {α β : Type} [has_add β] : has_add (α → β) :=
  { add := fun f g x => f x + g x }

--#reduce (fun (_x : Nat) => (1 : Nat)) + (fun (_x : Nat) => (2 : Nat))

end hidden

-- The subsequent examples also use the custom classes, not built-in replacements.
open hidden

-- Lean 3's `#print classes` and `#print instances inhabited` are not commands
-- in Lean 4. Inspect the custom class and its named instances directly:
--#print hidden.inhabited
--#print hidden.Prop_inhabited
--#print hidden.prod_inhabited
--#print hidden.fun_inhabited
--#synth inhabited Nat -- selects one instance; it does not list all instances

@[instance_reducible] def foo : has_add Nat := by infer_instance
@[instance_reducible] def bar : inhabited (Nat → Nat) := by infer_instance

@[instance_reducible] def baz : has_add Nat := inferInstance
@[instance_reducible] def bla : inhabited (Nat → Nat) := inferInstance

--#print foo
--#reduce foo

--#print bar
--#reduce bar

--#reduce (by infer_instance : inhabited Nat)
--#reduce (inferInstance : inhabited Nat)

-- Standalone predicate sets: no external set library is needed for this example.
abbrev set (α : Type) := α → Prop
instance {α : Type} : EmptyCollection (set α) := ⟨fun _ => False⟩

-- example {α : Type} : inhabited (set α) := by infer_instance

@[instance_reducible] def inhabited.set (α : Type) : inhabited (set α) := ⟨∅⟩

--#print inhabited.set
--#reduce inhabited.set Nat

set_option trace.Meta.synthInstance true
-- Lean 4 bounds instance term size rather than Lean 3's instance search depth.
set_option synthInstance.maxSize 5
