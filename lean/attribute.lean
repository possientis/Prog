universe u
variable {α : Type u}

def isPrefix (xs : List α) (ys : List α) : Prop :=
  ∃ (t : List α), xs ++ t = ys

--#check @isPrefix
--#print isPrefix

local infix:50 (priority := high) " <+: " => isPrefix

@[simp]
theorem List.isPrefixRefl : ∀ (xs : List α), xs <+: xs :=
  fun xs => ⟨[], by simp⟩

theorem L1 : [1,2,3] <+: [1,2,3] := by simp

--#check @List.isPrefixRefl

--#check L1

@[simp]
theorem List.isPrefixRefl' : ∀ (xs : List α), xs <+: xs :=
  fun xs => ⟨[], by simp⟩


--#check @List.isPrefixRefl'

theorem List.isPrefixRefl3 : ∀ (xs : List α), xs <+: xs :=
  fun xs => ⟨[], by simp⟩

attribute [simp] List.isPrefixRefl3

@[local simp]
theorem List.isPrefixRefl4 : ∀ (xs : List α), xs <+: xs :=
  fun xs => ⟨[], by simp⟩
