import MIL.Common

#eval "Hello, world!"
#check 2 + 2

def f (x:ℕ) : ℕ := x + 3
def g : ℕ -> ℕ := λα => α + 1

#check f

def FermatLastTheorem := ∀ x y z n : ℕ,
  n > 2                   -> 
  x * y * z ≠ 0           -> 
  x ^ n + y ^ n ≠ z ^ n

theorem easy : 2 + 2 = 4 := by rfl


example : ∀ n m : ℕ, Even n -> Even (m * n)
  := by
  intro n m ⟨k,H1⟩; use (m * k); rw [H1]; ring
