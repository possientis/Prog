set_option pp.explicit true
set_option pp.universes true
set_option pp.notation false
-- Lean 4's natural-number literal printing option replaces the old pp.numerals.
set_option pp.natLit false

#check 2 + 2 = 4

#reduce (fun x => x + 2) = (fun x => x + 3)

#check (fun x => x + 1) 1

set_option pp.beta true

#check (fun x => x + 1) 1
