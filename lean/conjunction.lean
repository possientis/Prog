
theorem L1 : ∀ (p q : Prop), p → q → p ∧ q :=
  fun p q (hp : p) (hq : q) => And.intro hp hq

-- The old and.elim_left / and.elim_right names are now And.left / And.right.
theorem L2 : ∀ (p q : Prop), p ∧ q → p :=
  fun p q (h : p ∧ q) => And.left h

theorem L2' : ∀ (p q : Prop), p ∧ q → p :=
  fun p q (h : p ∧ q) => And.left h

theorem L3 : ∀ (p q : Prop), p ∧ q → q :=
  fun p q (h : p ∧ q) => And.right h

theorem L3' : ∀ (p q : Prop), p ∧ q → q :=
  fun p q (h : p ∧ q) => And.right h

theorem L4 : ∀ (p q : Prop), p ∧ q → q ∧ p :=
  fun p q (h : p ∧ q) => And.intro (And.right h) (And.left h)

theorem L4' : ∀ (p q : Prop), p ∧ q → q ∧ p :=
  fun p q (h : p ∧ q) => ⟨(And.right h), (And.left h)⟩ -- \langle, \rangle, or \< \>

-- The old ASCII constructor notation (| ... , ... |) is now written ⟨... , ...⟩.
theorem L4'' : ∀ (p q : Prop), p ∧ q → q ∧ p :=
  fun p q (h : p ∧ q) => ⟨(And.right h), (And.left h)⟩


--#check L1
--#check L2
--#check L2'
--#check L3
--#check L3'
--#check L4
--#check L4'
--#check L4''

variable (l : List Nat)

-- List.head requires a proof that the list is nonempty; head! works without one.
--#check List.head! l
--#check l.head!

theorem L5 : ∀ (p q : Prop), p ∧ q → q ∧ p :=
  fun p q (h : p ∧ q) => ⟨h.right, h.left⟩

--#check L5

theorem L6 : ∀ (p q : Prop), p ∧ q → q ∧ p ∧ q :=
  fun p q (h : p ∧ q) => ⟨h.right, ⟨h.left, h.right⟩⟩
--#check L6
