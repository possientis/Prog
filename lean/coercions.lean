variable (m n : Nat)
variable (i j : Int)
universe u
universe v

--#check i + j
--#check i + m + j
--#check i + m + n

-- ↑ is \u

--#check ↑m + i
--#check (↑m : Int) + i

-- Lean 4 already supplies this coercion; this named instance illustrates it.
instance bool_to_Prop : Coe Bool Prop := ⟨fun b => b = true⟩

--#reduce if true then 3 else 5
--#reduce if false then 3 else 5

open List

-- Predicate sets are not supplied by Lean's default imports. These small
-- definitions retain the original set examples without requiring Mathlib.
def set (α : Type u) := α → Prop

namespace set

instance {α : Type u} : EmptyCollection (set α) := ⟨fun _ => False⟩
instance {α : Type u} : Singleton α (set α) := ⟨fun a x => x = a⟩
instance {α : Type u} : Insert α (set α) := ⟨fun a s x => x = a ∨ s x⟩
instance {α : Type u} : Union (set α) := ⟨fun s t x => s x ∨ t x⟩

end set

-- Preserve the original definition: it discards every element and returns ∅.
def toSet {α : Type u} : List α → set α
  | [] => ∅
  | _ :: xs => toSet xs

instance toSetCoe (α : Type u) : Coe (List α) (set α) := ⟨toSet⟩

def s₁ : set Nat := {1,2}
def l₁ : List Nat := [3,4]

--#check s₁ ∪ l₁
--#reduce s₁ ∪ l₁

-- For literal lists, an explicit type or coercion makes the intent clear.
--#check s₁ ∪ ([3,4] : List Nat)
--#check s₁ ∪ (↑([3,4] : List Nat) : set Nat)

instance coe_subtype2 {α : Type u} {p : α → Prop} : CoeOut {x // p x} α :=
  ⟨fun s => Subtype.val s⟩

-- CoeTC supplies the transitive closure of Coe.

namespace hidden
-- Numeric casts normally use CoeTail. Supply a local direct Coe so the
-- following generic Coe-based list-lifting example also applies to Nat/Int.
local instance : Coe Nat Int := ⟨Int.ofNat⟩

instance lift_list {α : Type u} {β : Type v} [Coe α β] :
    Coe (List α) (List β) := ⟨fun xs => List.map (fun (x : α) => (Coe.coe x : β)) xs⟩
variable (xs : List Nat)
variable (ys : List Int)
--#check (↑xs : List Int) ++ ys
end hidden

structure Semigroup : Type (u+1) where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)

instance Semigroup_has_mul (S : Semigroup) : Mul S.carrier := ⟨S.mul⟩

--#check Semigroup.carrier

instance Semigroup_to_sort : CoeSort Semigroup (Type u) := ⟨fun S => S.carrier⟩

example (S : Semigroup) (a b c : S) : (a * b) * c = a * (b * c) :=
  Semigroup.mul_assoc S a b c

structure morphism (S1 S2 : Semigroup) where
  mor : S1 → S2
  resp_mul : ∀ a b : S1, mor (a * b) = mor a * mor b

--#check @morphism.mor

instance morphism_to_fun (S1 S2 : Semigroup) :
    CoeFun (morphism S1 S2) (fun _ => S1 → S2) := ⟨fun m => m.mor⟩

theorem resp_mul {S1 S2 : Semigroup} (f : morphism S1 S2) (a b : S1) :
  f (a * b) = f a * f b := f.resp_mul a b

theorem L1 (S1 S2 : Semigroup) (f : morphism S1 S2) (a : S1) :
    f (a * a * a) = f a * f a * f a := calc
  f (a * a * a) = f (a * a) * f a := by rw [resp_mul]
  _ = f a * f a * f a             := by rw [resp_mul]

--#check @L1
--set_option pp.coercions false
--#check @L1
