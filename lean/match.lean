def is_not_zero (n : Nat) : Bool :=
  match n with
  | 0       => false
  | (_ + 1) => true

universe u

def filter {α : Type u} (p : α → Bool) : List α → List α
| [] => []
| x :: xs =>
  match p x with
  | true  => x :: filter p xs
  | false => filter p xs

example : filter is_not_zero [1,0,0,3,0] = [1,3] := rfl

def foo (n : Nat) (b c : Bool) : Nat := 5 +
  match n - 5, b && c with
  | 0,     true  => 0
  | m + 1, true  => m + 7
  | 0,     false => 5
  | m + 1, false => m + 3

--#eval foo 7 true false

example : foo 7 true false = 9 := rfl

def bar₁ : Nat × Nat → Nat
| (m, n) => m + n

def bar₂ (p : Nat × Nat) : Nat :=
  match p with
  | (m, n) => m + n

def bar₃ : Nat × Nat → Nat :=
  fun ⟨m,n⟩ => m + n

def bar₄ (p : Nat × Nat) : Nat :=
  let ⟨m,n⟩ := p
  m + n

example (p q : Nat → Prop) : (∃ x, p x) → (∃ y, q y) → ∃ x y, p x ∧ q y
| ⟨x, px⟩, ⟨y, qy⟩ => ⟨x, y, px, qy⟩

example (p q : Nat → Prop) : (∃ x, p x) → (∃ y, q y) → ∃ x y, p x ∧ q y
| ⟨x, px⟩, ⟨y, qy⟩ => ⟨x, ⟨y, ⟨px, qy⟩⟩⟩

example (p q : Nat → Prop) (H1 : ∃ x, p x) (H2 : ∃ y, q y) : ∃ x y, p x ∧ q y :=
  match H1, H2 with
  | ⟨x, px⟩, ⟨y, qy⟩ => ⟨x, y, px, qy⟩

example (p q : Nat → Prop) : (∃ x, p x) → (∃ y, q y) → ∃ x y, p x ∧ q y :=
  fun ⟨x, px⟩ ⟨y, qy⟩ => ⟨x, y, px, qy⟩

example (p q : Nat → Prop) (H1 : ∃ x, p x) (H2 : ∃ y, q y) : ∃ x y, p x ∧ q y :=
  let ⟨x, px⟩ := H1
  let ⟨y, qy⟩ := H2
  ⟨x, y, px, qy⟩

open Function

--#print Surjective

universe v w

theorem surjective_comp : ∀ {α : Type u} {β : Type v} {γ : Type w} {f : α → β} {g : β → γ},
  Surjective f → Surjective g → Surjective (g ∘ f) :=
    fun {α : Type u} {β : Type v} {γ : Type w} {f : α → β} {g : β → γ} =>
      fun (Hf : Surjective f) (Hg : Surjective g) =>
        fun (z : γ) =>
          match Hg z with
          | ⟨y, py⟩ =>
            match Hf y with
            | ⟨x, px⟩ => ⟨x, by simp [px, py]⟩
