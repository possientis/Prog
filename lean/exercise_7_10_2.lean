namespace hidden

open List

universe u

-- Structural equations preserve the original inductive definitions and
-- allow Lean 4 to generate executable code.
def length {α : Type u} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: xs => length xs + 1

--#check @length

def reverse {α : Type u} (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: xs => reverse xs ++ [x]

theorem length_app : ∀ (α : Type u) (xs ys : List α),
    length (xs ++ ys) = length xs + length ys := by
  intro α xs ys
  induction xs with
  | nil =>
    calc
      length ([] ++ ys) = length ys := by rfl
      _ = 0 + length ys := by rw [Nat.zero_add]
      _ = length [] + length ys := by rfl
  | cons x xs IH =>
    calc
      length ((x :: xs) ++ ys) = length (x :: (xs ++ ys)) := by rfl
      _ = length (xs ++ ys) + 1 := by rfl
      _ = length xs + length ys + 1 := by rw [IH]
      _ = length xs + (length ys + 1) := by rw [Nat.add_assoc]
      _ = length xs + (1 + length ys) := by rw [Nat.add_comm 1]
      _ = length xs + 1 + length ys := by rw [Nat.add_assoc]
      _ = length (x :: xs) + length ys := by rfl

theorem length_rev : ∀ (α : Type u) (xs : List α),
    length (reverse xs) = length xs := by
  intro α xs
  induction xs with
  | nil =>
    calc
      length (reverse []) = length [] := by rfl
  | cons x xs IH =>
    calc
      length (reverse (x :: xs)) = length (reverse xs ++ [x]) := by rfl
      _ = length (reverse xs) + length [x] := by rw [length_app]
      _ = length xs + length [x] := by rw [IH]
      _ = length xs + 1 := by rfl
      _ = length (x :: xs) := by rfl

theorem rev_app : ∀ {α : Type u} (xs ys : List α),
    reverse (xs ++ ys) = reverse ys ++ reverse xs := by
  intro α xs
  induction xs with
  | nil =>
    intro ys
    calc
      reverse ([] ++ ys) = reverse ys := by rfl
      _ = reverse ys ++ [] := by rw [List.append_nil]
  | cons x xs IH =>
    intro ys
    calc
      reverse ((x :: xs) ++ ys) = reverse (x :: (xs ++ ys)) := by rfl
      _ = reverse (xs ++ ys) ++ [x] := by rfl
      _ = (reverse ys ++ reverse xs) ++ [x] := by rw [IH]
      _ = reverse ys ++ (reverse xs ++ [x]) := by rw [List.append_assoc]
      _ = reverse ys ++ reverse (x :: xs) := by rfl

theorem rev_rev : ∀ {α : Type u} (xs : List α),
    reverse (reverse xs) = xs := by
  intro α xs
  induction xs with
  | nil =>
    calc
      @reverse α (reverse []) = reverse nil := by rfl
      _ = [] := by rfl
  | cons x xs IH =>
    calc
      reverse (reverse (x :: xs)) = reverse (reverse xs ++ [x]) := by rfl
      _ = reverse [x] ++ reverse (reverse xs) := by rw [rev_app]
      _ = reverse [x] ++ xs := by rw [IH]
      _ = reverse (x :: []) ++ xs := by rfl
      _ = (reverse [] ++ [x]) ++ xs := by rfl
      _ = ([] ++ [x]) ++ xs := by rfl
      _ = [x] ++ xs := by rfl
      _ = (x :: []) ++ xs := by rfl
      _ = x :: ([] ++ xs) := by rfl
      _ = x :: xs := by rfl

end hidden
