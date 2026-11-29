variable {α : Type}

def isPrefix (xs : List α) (ys : List α) : Prop :=
  ∃ (t : List α), xs ++ t = ys

instance list_has_le : LE (List α) := ⟨isPrefix⟩

theorem List.isPrefixRelf : ∀ (xs : List α), xs ≤ xs :=
  fun xs => ⟨[], by simp⟩

section
attribute [local instance] list_has_le

theorem foo (xs : List α) : xs ≤ xs := ⟨[], by simp⟩
end
