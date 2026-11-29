section

variable (a b c d e : Nat)
variable (h1 : a = b)
variable (h2 : b = c + 1)
variable (h3 : c = d)
variable (h4 : e = 1 + d)

include h1 h2 h3 h4

theorem L1 : a = e := calc
  a = b     := h1
  _ = c + 1 := h2
  _ = d + 1 := h3 ▸ rfl
  _ = 1 + d := Nat.add_comm _ _
  _ = e     := Eq.symm h4

--#check L1

theorem L2 : a = e := calc
  a = b     := by rw [h1]
  _ = c + 1 := by rw [h2]
  _ = d + 1 := by rw [h3]
  _ = 1 + d := by rw [Nat.add_comm]
  _ = e     := by rw [h4]

--#check L2


theorem L3 : a = e := calc
  a = d + 1 := by rw [h1, h2, h3]
  _ = 1 + d := by rw [Nat.add_comm]
  _ = e     := by rw [h4]


--#check L3

theorem L4 : a = e := by rw [h1, h2, h3, Nat.add_comm, h4]

--#check L4

theorem L5 : a = e := by simp [h1, h2, h3, h4, Nat.add_comm]

--#check L5

end


theorem L6 : ∀ (x y z t : Nat), x = y → y ≤ z → z + 1 < t → x < t :=
  fun x y z t p q r => show x < t from
    calc
      x = y     := p
      _ < y + 1 := Nat.lt_succ_self y
      _ ≤ z + 1 := Nat.succ_le_succ q
      _ < t     := r

--#check L6

theorem L7 : ∀ (x y : Nat), (x + y)*(x + y) = x * x + y * x + x * y + y * y :=
  fun x y => calc
    (x + y) * (x + y) = (x + y) * x + (x + y) * y := by rw [Nat.mul_add]
    _ = x * x + y * x + (x + y) * y               := by rw [Nat.add_mul]
    _ = x * x + y * x + (x * y + y * y)           := by rw [Nat.add_mul]
    _ = x * x + y * x + x * y + y * y             := by rw [← Nat.add_assoc] -- \l

--#check L7

theorem L8 : ∀ (x y : Nat), (x + y)*(x + y) = x * x + y * x + x * y + y * y :=
  fun x y => by rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, ← Nat.add_assoc]

--#check L8

theorem L9 : ∀ (x y : Nat), (x + y)*(x + y) = x * x + y * x + x * y + y * y :=
  fun x y => by simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc]


--#check L9
