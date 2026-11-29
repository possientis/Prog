def Env : Type := String → Nat

def env : List (String × Nat) → Env
  | [] => fun _ => 0
  | (v, n) :: xs => fun s => if s = v then n else env xs s

-- Minimal predicate sets for this standalone development (no Mathlib needed).
abbrev set (α : Type u) := α → Prop

instance {α : Type u} : EmptyCollection (set α) := ⟨fun _ => False⟩
instance {α : Type u} : Singleton α (set α) := ⟨fun a x => x = a⟩
instance {α : Type u} : Union (set α) := ⟨fun s t x => s x ∨ t x⟩
instance {α : Type u} : Membership α (set α) := ⟨fun s x => s x⟩
