universe u

inductive ImageOf {α β : Type u} (f : α → β) : β → Type u
| Imf : ∀ (x : α), ImageOf f (f x)

open ImageOf

def inverse {α β : Type u} {f : α → β} : ∀ (y : β), ImageOf f y → α
| .(f x), Imf x => x
-- Lean 4 keeps the constructor's parameter f implicit; the index remains inaccessible.

inductive Vec (α : Type u) : Nat → Type u
| Nil : Vec α 0
| Cons : ∀ {n : Nat}, α → Vec α n → Vec α (n + 1)

open Vec

namespace Vec
local infixr:67 (priority := high) " :: " => Cons

variable {α : Type u}

def add [Add α] : ∀ {n : Nat}, Vec α n → Vec α n → Vec α n
| 0, Nil, Nil => Nil
| (_n + 1), (Cons x xs), (Cons y ys) => Cons (x + y) (add xs ys)

end Vec
