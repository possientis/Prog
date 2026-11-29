import Lean

-- Standalone Lean 4 inspection examples; no mathlib is required.
-- `Lean` supplies the environment APIs used by the `run_cmd` queries below.
def foo {α : Type} (x : α) : α := x

#check foo
#check @foo
#reduce foo
#reduce (foo Nat.zero)
#print foo

-- Lean 4 has no built-in `#print notation` catalogue. Instead, inspect a
-- representative use with notation disabled to see its elaborated meaning.
-- This is a focused notation example, not a listing of all parser entries.
set_option pp.notation false in
#check (fun (xs ys : List Nat) => xs ++ ys)

-- The old bare `#print axioms` listed axioms globally. Lean 4 instead asks
-- which axioms a particular declaration depends on (here, our identity).
#print axioms foo

-- Replacement for `#print classes`: query the actual imported environment.
-- The list includes classes from `Lean`, not just the implicit `Init` import.
run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.toList.map Prod.fst |>.filter (Lean.isClass env)
  Lean.logInfo m!"Classes: {names.mergeSort Lean.Name.lt}"

-- `has_add` is now `Add` (with `HAdd` providing heterogeneous `+`).
-- There is no built-in `#print instances`: `#synth` shows a selected instance
-- for a concrete type, rather than enumerating every registered instance.
#synth Add Nat
#synth Add Int

-- Replacement for `#print notation +`: inspect both the underlying method
-- and a fully explicit elaboration, including the selected instance.
#print HAdd.hAdd
set_option pp.all true in
#check (fun (x y : Nat) => x + y)

-- Replacements for `#print prefix nat` and `#print prefix nat.le`.
-- Names are capitalized in Lean 4. These queries list declarations whose
-- names have the given hierarchical prefix, including the prefix itself.
-- `Nat.le` is a declaration as well as a possible prefix, not `Nat.Le`.
run_cmd do
  let env ← Lean.getEnv
  for namePrefix in [`Nat, `Nat.le] do
    let names := env.constants.toList.map Prod.fst |>.filter namePrefix.isPrefixOf
    Lean.logInfo m!"Declarations with prefix {namePrefix}: {names.mergeSort Lean.Name.lt}"

-- The old `ring` / `group` algebra classes have no direct `Ring` / `Group`
-- counterpart in the default core environment. Do not install mathlib just
-- for these inspection examples. Use the existing core `Mul` class instead:
-- it supplies multiplication only, NOT the laws or other operations of a
-- ring or group. This substitution preserves class inspection, not algebra.
-- Replacement for `#print instances ring`: selected multiplication instances.
#synth Mul Nat
#synth Mul Int

-- Replacement for `#print fields ring`: printing a structure/class in Lean 4
-- already displays its fields, constructor and other structure information.
#print Mul

#print List.append
-- `#print definition list.append`: the `definition` keyword is no longer
-- needed; the same command prints the body (intentionally repeated).
#print List.append
-- `#print inductive nat`: the `inductive` keyword is no longer needed.
#print Nat
-- `#print inductive group`: inspect the genuine core class chosen above.
-- Classes are structures, hence inductive types; this is not a group class.
#print Mul
