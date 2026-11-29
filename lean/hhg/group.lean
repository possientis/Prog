import Init

/-!
Lean 4 port, standalone (no Mathlib).
Core's `Lean.Grind.Ring`/`Field` were inspected, but additionally bundle
scalar actions and integer powers absent from this exercise. The compatibility
classes below retain the original lowercase names and ALL original group,
ring, and field laws, rather than replacing algebra by operation-only classes.
`field` additionally records inv_zero. Subtraction/division and canonical casts
are defined from these operations; `has_pow` is now Lean 4's `Pow`.
Inspection commands below therefore inspect these local full-law classes.
-/
universe u

class add_group (α : Type u) extends Add α, Zero α, Neg α where
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a
  add_left_neg : ∀ a : α, -a + a = 0

export add_group (add_assoc zero_add add_zero add_left_neg)

instance [add_group α] : Sub α := ⟨fun a b => a + -b⟩

class ring (α : Type u) extends add_group α, Mul α, One α where
  add_comm : ∀ a b : α, a + b = b + a
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  mul_one : ∀ a : α, a * 1 = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : α, (a + b) * c = a * c + b * c

export ring (add_comm mul_assoc one_mul mul_one left_distrib right_distrib)

/-- Canonical natural-number cast, not an injection in characteristic two. -/
def ring.natCast [ring α] : Nat → α
  | 0 => 0
  | n + 1 => ring.natCast n + 1

instance [ring α] : NatCast α := ⟨ring.natCast⟩
instance (priority := 50) [ring α] (n : Nat) : OfNat α n := ⟨ring.natCast n⟩
instance [ring α] : IntCast α := ⟨fun
  | .ofNat n => ring.natCast n
  | .negSucc n => -ring.natCast (n + 1)⟩

class field (α : Type u) extends ring α, Inv α where
  zero_ne_one : (0 : α) ≠ 1
  mul_inv_cancel : ∀ a : α, a ≠ 0 → a * a⁻¹ = 1
  inv_mul_cancel : ∀ a : α, a ≠ 0 → a⁻¹ * a = 1
  mul_comm : ∀ a b : α, a * b = b * a
  inv_zero : (0 : α)⁻¹ = 0

export field (mul_comm)
instance [field α] : Div α := ⟨fun a b => a * b⁻¹⟩

inductive ℤ₂ : Type
| zero
| one

def ℤ₂.add : ℤ₂ → ℤ₂ → ℤ₂
| ℤ₂.zero, x       => x
| x,       ℤ₂.zero => x
| ℤ₂.one,  ℤ₂.one  => ℤ₂.zero

-- figure out what you need to provide to define an add_group instance
--#print add_group

theorem ℤ₂.add_assoc : ∀ (x y z : ℤ₂), ℤ₂.add (ℤ₂.add x y) z = ℤ₂.add x (ℤ₂.add y z) :=
by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem ℤ₂.zero_add : ∀ (x : ℤ₂), ℤ₂.add ℤ₂.zero x = x :=
by
  intro x; cases x <;> rfl

theorem ℤ₂.add_zero : ∀ (x : ℤ₂), ℤ₂.add x ℤ₂.zero = x :=
by
  intro x; cases x <;> rfl

def ℤ₂.neg : ℤ₂ → ℤ₂
| x => x

theorem ℤ₂.add_left_neg : ∀ (x : ℤ₂), ℤ₂.add (ℤ₂.neg x) x = ℤ₂.zero :=
by
  intro x; cases x <;> rfl

instance ℤ₂.add_group : add_group ℤ₂ :=
  { add          := ℤ₂.add
    add_assoc    := ℤ₂.add_assoc
    zero         := ℤ₂.zero
    zero_add     := ℤ₂.zero_add
    add_zero     := ℤ₂.add_zero
    neg          := ℤ₂.neg
    add_left_neg := ℤ₂.add_left_neg
  }

theorem ℤ₂.L₁ : ∀ (x y z : ℤ₂), (x + y) + z = x + (y + z) :=
by
  intro x y z; apply add_assoc

theorem ℤ₂.L₂ : ∀ (x : ℤ₂), 0 + x = x :=
by
  intro x; apply zero_add

theorem ℤ₂.L₃ : ∀ (x : ℤ₂), x + 0 = x :=
by
  intro x; apply add_zero

theorem ℤ₂.L₄ : ∀ (x : ℤ₂), (-x) + x = 0 :=
by
  intro x; apply add_left_neg

def ℤ₂.mul : ℤ₂ → ℤ₂ → ℤ₂
| ℤ₂.one,  x        => x
| x,       ℤ₂.one   => x
| ℤ₂.zero, ℤ₂.zero  => ℤ₂.zero

--#print ring

theorem ℤ₂.add_comm : ∀ (a b : ℤ₂), a + b = b + a :=
by
  intro x y; cases x <;> cases y <;> rfl

theorem ℤ₂.mul_assoc : ∀ (x y z : ℤ₂),
  ℤ₂.mul (ℤ₂.mul x y) z = ℤ₂.mul x (ℤ₂.mul y z) :=
by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem ℤ₂.one_mul : ∀ (x : ℤ₂), ℤ₂.mul ℤ₂.one x = x :=
by
  intro x; cases x <;> rfl

theorem ℤ₂.mul_one : ∀ (x : ℤ₂), ℤ₂.mul x ℤ₂.one = x :=
by
  intro x; cases x <;> rfl

theorem ℤ₂.left_distrib : ∀ (x y z : ℤ₂),
  ℤ₂.mul x (y + z) = ℤ₂.mul x y + ℤ₂.mul x z :=
by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem ℤ₂.right_distrib : ∀ (x y z : ℤ₂),
  ℤ₂.mul (x + y) z = ℤ₂.mul x z + ℤ₂.mul y z :=
by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

instance ℤ₂.ring : ring ℤ₂ :=
  { add            := ℤ₂.add
    add_assoc      := ℤ₂.add_assoc
    zero           := ℤ₂.zero
    zero_add       := ℤ₂.zero_add
    add_zero       := ℤ₂.add_zero
    neg            := ℤ₂.neg
    add_left_neg   := ℤ₂.add_left_neg
    add_comm       := ℤ₂.add_comm
    mul            := ℤ₂.mul
    mul_assoc      := ℤ₂.mul_assoc
    one            := ℤ₂.one
    one_mul        := ℤ₂.one_mul
    mul_one        := ℤ₂.mul_one
    left_distrib   := ℤ₂.left_distrib
    right_distrib  := ℤ₂.right_distrib
  }


--#print field


def ℤ₂.inv : ℤ₂ → ℤ₂ := fun x => x

theorem ℤ₂.zero_ne_one : ℤ₂.zero ≠ ℤ₂.one :=
by
  intro H₁; cases H₁

theorem ℤ₂.mul_inv_cancel : ∀ (x : ℤ₂), x ≠ 0 → x * ℤ₂.inv x = 1 :=
by
  intro x H₁
  cases x with
  | zero => exact False.elim (H₁ rfl)
  | one => rfl

theorem ℤ₂.inv_mul_cancel : ∀ (x : ℤ₂), x ≠ 0 → ℤ₂.inv x * x = 1 :=
by
  intro x H₁
  cases x with
  | zero => exact False.elim (H₁ rfl)
  | one => rfl

theorem ℤ₂.mul_comm : ∀ (x y : ℤ₂), x * y = y * x :=
by
  intro x y; cases x <;> cases y <;> rfl

instance ℤ₂.field : field ℤ₂ :=
  { add            := ℤ₂.add
    add_assoc      := ℤ₂.add_assoc
    zero           := ℤ₂.zero
    zero_add       := ℤ₂.zero_add
    add_zero       := ℤ₂.add_zero
    neg            := ℤ₂.neg
    add_left_neg   := ℤ₂.add_left_neg
    add_comm       := ℤ₂.add_comm
    mul            := ℤ₂.mul
    mul_assoc      := ℤ₂.mul_assoc
    one            := ℤ₂.one
    one_mul        := ℤ₂.one_mul
    mul_one        := ℤ₂.mul_one
    left_distrib   := ℤ₂.left_distrib
    right_distrib  := ℤ₂.right_distrib
    inv            := ℤ₂.inv
    zero_ne_one    := ℤ₂.zero_ne_one
    mul_inv_cancel := ℤ₂.mul_inv_cancel
    inv_mul_cancel := ℤ₂.inv_mul_cancel
    mul_comm       := ℤ₂.mul_comm
    inv_zero       := rfl
  }

--#reduce (1 : ℤ₂) * 0 / (0 - 1)

--#reduce (3 : ℤ₂)

def ℤ₂.pow (x : ℤ₂) : Nat → ℤ₂
| 0       => ℤ₂.one
| (n + 1) => x * ℤ₂.pow x n


instance ℤ₂.has_pow : Pow ℤ₂ Nat :=
  { pow := ℤ₂.pow
  }


theorem ring_x_x : ∀ (x : ℤ₂), x + x = 2 * x :=
by
  intro x; cases x <;> rfl

theorem ring_xx : ∀ (x : ℤ₂), x*x = x^2 :=
by
  intro x; cases x <;> rfl

theorem ring_ex2 : ∀ (x y : ℤ₂),
  (x + y)^2 = x^2 + 2*x*y + y^2 :=
by
  intro x y
  calc
    (x + y)^2       = (x + y) * (x + y) := by rw [ring_xx]
    _             = x*(x + y) + y*(x + y) := by rw [right_distrib]
    _             = x*x + x*y + y*(x + y) := by rw [left_distrib]
    _             = x*x + x*y + (y*x + y*y) := by rw [left_distrib]
    _             = x*x + (x*y + (y*x + y*y)) := by rw [add_assoc]
    _             = x*x + (x*y + y*x + y*y) := by rw [add_assoc]
    _             = x*x + (x*y + x*y + y*y) := by rw [(mul_comm y x)]
    _             = x*x + (2*(x*y) + y*y) := by rw [ring_x_x]
    _             = x*x + (2*x*y + y*y) := by rw [mul_assoc]
    _             = x*x + 2*x*y + y*y := by rw [add_assoc]
    _             = x^2 + 2*x*y + y*y := by rw [ring_xx]
    _             = x^2 + 2*x*y + y^2 := by rw [ring_xx]

theorem ring_ex3 : ∀ (x y : ℤ₂),
  (x + y)^3 = x^3 + 3*x^2*y + 3*x*y^2 + y^3 :=
by
  intro x y
  calc
    (x + y)^3 = (x + y)*(x + y)^2 := by rfl
    _       = (x + y)*(x^2 + 2*x*y + y^2) := by rw [ring_ex2]
    _       = x*(x^2 + 2*x*y + y^2) + y*(x^2 + 2*x*y + y^2) := by rw [right_distrib]
    _       = (x*(x^2 + (2*x*y)) + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rw [left_distrib]
    _       = (x*x^2 + x*(2*x*y) + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rw [left_distrib]
    _       = (x^3 + x*(2*x*y) + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rfl
    _       = (x^3 + x*(2*x)*y + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rw [(mul_assoc x (2*x) y)]
    _       = (x^3 + x*2*x*y + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rw [(mul_assoc x 2 x)]
    _       = (x^3 + 2*x*x*y + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rw [(mul_comm x 2)]
    _       = (x^3 + 2*(x*x)*y + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rw [(mul_assoc 2 x x)]
    _       = (x^3 + 2*x^2*y + x*y^2) + y*(x^2 + 2*x*y + y^2) := by rw [ring_xx]
    _       = (x^3 + 2*x^2*y + x*y^2) + (y*(x^2 + 2*x*y) + y*y^2) := by rw [left_distrib]
    _       = (x^3 + 2*x^2*y + x*y^2) + (y*(x^2 + 2*x*y) + y^3) := by rfl
    _       = (x^3 + 2*x^2*y + x*y^2) + (y*x^2 + y*(2*x*y) + y^3) := by rw [left_distrib]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + y*(2*x*y) + y^3) := by rw [(mul_comm y (x^2))]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + y*(2*x)*y + y^3) := by rw [(mul_assoc y (2*x) y)]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + y*2*x*y + y^3) := by rw [(mul_assoc y 2 x)]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + 2*y*x*y + y^3) := by rw [(mul_comm y 2)]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + 2*(y*x)*y + y^3) := by rw [(mul_assoc 2 y x)]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + 2*(x*y)*y + y^3) := by rw [(mul_comm y x)]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + 2*(x*y*y) + y^3) := by rw [(mul_assoc 2 (x*y) y)]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + 2*(x*(y*y)) + y^3) := by rw [(mul_assoc x y y)]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + 2*(x*y^2) + y^3) := by rw [ring_xx]
    _       = (x^3 + 2*x^2*y + x*y^2) + (x^2*y + 2*x*y^2 + y^3) := by rw [(mul_assoc 2 x (y^2))]
    _       = x^3 + 2*x^2*y + x*y^2 + (x^2*y + 2*x*y^2) + y^3 := by rw [(add_assoc (x^3 + 2*x^2*y + x*y^2))]
    _       = x^3 + 2*x^2*y + x*y^2 + x^2*y + 2*x*y^2 + y^3 := by rw [(add_assoc (x^3 + 2*x^2*y + x*y^2) (x^2*y))]
    _       = x^3 + 2*x^2*y + (x*y^2 + x^2*y) + 2*x*y^2 + y^3 := by rw [(add_assoc (x^3 + 2*x^2*y) (x*y^2) (x^2*y))]
    _       = x^3 + 2*x^2*y + (x^2*y + x*y^2) + 2*x*y^2 + y^3 := by rw [(add_comm (x*y^2) (x^2*y))]
    _       = x^3 + 2*x^2*y + x^2*y + x*y^2 + 2*x*y^2 + y^3 := by rw [(add_assoc (x^3 + 2*x^2*y) (x^2*y) (x*y^2))]
    _       = x^3 + (2*x^2*y + x^2*y) + x*y^2 + 2*x*y^2 + y^3 := by rw [(add_assoc (x^3) (2*x^2*y) (x^2*y))]
    _       = x^3 + (2*x^2*y + 1*x^2*y) + x*y^2 + 2*x*y^2 + y^3 := by rw [one_mul]
    _       = x^3 + (2*(x^2*y) + 1*x^2*y) + x*y^2 + 2*x*y^2 + y^3 := by rw [(mul_assoc 2 (x^2) y)]
    _       = x^3 + (2*(x^2*y) + 1*(x^2*y)) + x*y^2 + 2*x*y^2 + y^3 := by rw [(mul_assoc 1 (x^2) y)]
    _       = x^3 + (2 + 1)*(x^2*y) + x*y^2 + 2*x*y^2 + y^3 := by rw [right_distrib]
    _       = x^3 + (2 + 1)*x^2*y + x*y^2 + 2*x*y^2 + y^3 := by rw [(mul_assoc (2 + 1) (x^2) y)]
    _       = x^3 + 3*x^2*y + x*y^2 + 2*x*y^2 + y^3 := by rfl
    _       = x^3 + 3*x^2*y + 1*(x*y^2) + 2*x*y^2 + y^3 := by rw [one_mul]
    _       = x^3 + 3*x^2*y + 1*(x*y^2) + 2*(x*y^2) + y^3 := by rw [(mul_assoc 2 x (y^2))]
    _       = x^3 + 3*x^2*y + (1*(x*y^2) + 2*(x*y^2)) + y^3 := by rw [(add_assoc (x^3 + 3*x^2*y) (1*(x*y^2)) (2*(x*y^2)))]
    _       = x^3 + 3*x^2*y + (1 + 2)*(x*y^2) + y^3 := by rw [right_distrib]
    _       = x^3 + 3*x^2*y + 3*(x*y^2) + y^3 := by rfl
    _       = x^3 + 3*x^2*y + 3*x*y^2 + y^3 := by rw [(mul_assoc 3 x (y^2))]

theorem neg_mul_neg_nat : ∀ (n : Nat) (z : Int), (- z) * (- n) = z * n := by
  intro n z
  exact Int.neg_mul_neg z (n : Int)


theorem norm_cast_ex1 : ∀ (n m : Nat), (m : Int) = (n : Int) → m = n :=
by
  intro n m H₁
  -- No norm_cast tactic is needed: Int.ofNat is an injective constructor.
  exact Int.ofNat.inj H₁


