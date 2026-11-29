namespace hidden  -- avoiding conflict with library

def divides (m n : Nat) : Prop := ∃ k, m * k = n

instance : Dvd Nat := ⟨divides⟩    -- for ∣ notation

def even (n : Nat) : Prop := divides 2 n  -- The ASCII | is not divisibility notation; use 2 ∣ n.

def prime (n : Nat) : Prop := ¬(n = 1) ∧ (∀ (m:Nat), divides m n → m = 1 ∨ m = n)

def primes_infinite : Prop := ∀ (n:Nat), ∃ (p:Nat), n ≤ p ∧ prime p

def Fermat_prime (n : Nat) : Prop := prime n ∧ ∃ (k:Nat), n = 2^(2^k) + 1

def Fermat_primes_infinite : Prop := ∀ (n:Nat), ∃ (p:Nat), n ≤ p ∧ Fermat_prime n

def Golbach : Prop := ∀ (n:Nat), 4 ≤ n ∧ even n → ∃(p q:Nat), prime p ∧ prime q ∧ n = p + q

--#print primes_infinite

end hidden