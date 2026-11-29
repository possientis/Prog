open Classical

-- Keep explicit pedagogical binders, including those used only implicitly.
set_option linter.unusedVariables false

variable (p : Prop)

----#check em p -- law of excluded middle

-- This requres law of exlcuded middle
theorem L1 : ∀ (p:Prop), ¬¬p → p := fun p h =>
  Or.elim (em p)
    (fun hp : p => hp)
    (fun hnp : ¬p => absurd hnp h)


----#check L1


theorem L2 : ∀ (p:Prop), ¬¬p → p := fun p h =>
  byCases
    (fun h1:p => h1)
    (fun h1:¬p => absurd h1 h)

----#check L2


theorem L3 : ∀ (p:Prop), ¬¬p → p := fun p h =>
  byContradiction
    (fun h1:¬p =>
      show False from h h1)

----#check L3


theorem L4 : ∀ (p q:Prop), ¬(p ∧ q) → ¬p ∨ ¬q := fun p q h =>
  Or.elim (em p) -- p ∨ ¬p
    (fun hp:p => Or.inr
      (show ¬q from
        (fun hq:q => h ⟨hp,hq⟩)))
    (fun hp:¬p => Or.inl
      (show ¬p from
        hp))

--#check L4


theorem L5 : ∀ (p q:Prop), ¬(p ∧ q) → ¬p ∨ ¬q := fun p q h =>
  Or.elim (em p)
    (fun hp: p => Or.inr
      (show ¬q from
        (fun hq:q => h ⟨hp,hq⟩)))
    (fun hp:¬p => Or.inl hp)

--#check L5


theorem L6 : ∀ (p q:Prop), ¬(p ∧ q) → ¬p ∨ ¬q := fun p q h =>
 Or.elim (em p)
   (fun hp:p =>
     Or.inr (fun hq:q => (h ⟨hp,hq⟩)))
   (fun hp:¬p =>
     Or.inl hp)

theorem L7 : ∀ (p q r:Prop), p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := fun p q r =>
  Iff.intro
  (fun h : p ∧ (q ∨ r) =>
    (show p ∧ q ∨ p ∧ r from
      (have hp:p := And.left h;
        (have hqr:q∨r := And.right h;
          (Or.elim hqr
            (fun hq:q => Or.inl ⟨hp,hq⟩)
            (fun hr:r => Or.inr ⟨hp,hr⟩))))))
  (fun h: p ∧ q ∨ p ∧ r => Or.elim h
    (fun hpq:p ∧ q =>
      (have hp:p := And.left hpq;
        (have hq:q := And.right hpq;
          ⟨hp,Or.inl hq⟩)))
    (fun hpr:p ∧ r =>
      (have hp:p := And.left hpr;
        (have hr:r := And.right hpr;
          ⟨hp,Or.inr hr⟩))))

--#check L7

-- not readable
theorem L8 : ∀ (α:Type) (p:α → Prop), (¬∀ (x:α), ¬p x) → ∃ (x:α), p x :=
fun α p H => byContradiction
  (fun H' => H (fun x P => (H' ⟨x,P⟩)))

--#check L8

-- is this better ?
theorem L9 : ∀ (α:Type) (p:α → Prop), (¬∀ (x:α), ¬p x) → ∃ (x:α), p x :=
  fun α p (H : ¬∀ x, ¬p x) => byContradiction
    (fun (H' : ¬∃ x, p x) => show False from
      H (show ∀ x, ¬p x from
        fun x (P : p x) => show False from
          H' (show ∃ x, p x from ⟨x,P⟩)))
--#check L9

-- constructive
theorem L10 : ∀ (α:Type) (r:Prop), (∃ (x:α), r) -> r :=
  fun α r ⟨x,H⟩ => show r from H

--#check L10

theorem L11 : ∀ (α:Type) (a:α) (r:Prop), r → (∃ (x:α), r) :=
  fun α a r (p:r) => show ∃ (x:α), r  from ⟨a,p⟩

--#check L11


theorem L12 : ∀ (α:Type) (r:Prop) (p:α → Prop), (∃x,p x ∧ r) ↔ (∃x,p x) ∧ r :=
  fun α r p => ⟨
    fun ⟨x,⟨H1,H2⟩⟩ =>
      show (∃x,p x) ∧ r from ⟨⟨x,H1⟩,H2⟩
  , fun ⟨⟨x,H1⟩,H2⟩ =>
      show ∃x, (p x ∧ r) from ⟨x, ⟨H1,H2⟩⟩⟩

--#check L12

theorem L13 : ∀ (α:Type) (p q:α → Prop),
  (∃ (x:α), p x ∨ q x) ↔ (∃ (x:α), p x) ∨ (∃ (x:α), q x) :=
  fun α p q => ⟨
    fun ⟨x,H⟩ => (
      Or.elim H
        (fun (H:p x) => Or.intro_left _ ⟨x,H⟩)
        (fun (H:q x) => Or.intro_right _ ⟨x,H⟩))
    ,
    fun H => (
      Or.elim H
        (fun ⟨x,H'⟩ => ⟨x,Or.intro_left _ H'⟩)
        (fun ⟨x,H'⟩ => ⟨x,Or.intro_right _ H'⟩))⟩

--#check L13

theorem L14 : ∀ (α:Type) (p:α → Prop),
  (∀ (x:α), p x) ↔ ¬ (∃ (x:α), ¬ p x) :=
  fun α p => ⟨
    fun H ⟨x,H'⟩ => (H' (H x))
  ,
    fun H' x => show p x from
      Or.elim (em (p x))
        (fun H => H)
        (fun H => False.elim
          (H' ⟨x,H⟩))⟩

--#check L14

theorem L15 : ∀ (α:Type) (p:α → Prop),
  (∃ (x:α), p x) ↔ ¬ (∀ (x:α), ¬ p x) :=
  fun α p => ⟨
    fun ⟨x,H⟩ =>
      fun (H':∀ x, ¬p x) => show False from
        ((H' x) H)
  ,
    fun (H:¬∀x, ¬p x) => byContradiction (
      fun H' => show False from (H
        (fun x P => show False from
          H' ⟨x,P⟩)))⟩

--#check L15


theorem L16 : ∀ (α:Type) (p:α → Prop),
  ¬(∃ (x:α), p x) ↔ (∀ (x:α), ¬ p x) :=
  fun α p => ⟨
    fun H x H' => H ⟨x,H'⟩
  ,
    fun H ⟨x,H'⟩ => (H x) H'⟩

--#check L16

theorem L17 : ∀ (α:Type) (p:α → Prop),
  ¬(∀ (x:α), p x) ↔ (∃ (x:α), ¬ p x) :=
  fun α p => ⟨
    fun H => byContradiction (
      fun H' => H (
        (fun x => byContradiction
          (fun P => H' ⟨x, P⟩))))
  ,
  fun ⟨x,H⟩ H' => H (H' x)⟩

--#check L17


theorem L18 : ∀ (α:Type) (p:α → Prop) (r:Prop),
  (∀ (x:α), p x → r) ↔ (∃ (x:α), p x) → r :=
  fun α p r => ⟨
    fun H ⟨x,H'⟩ => (H x) H'
  ,
    fun H x H' => H ⟨x,H'⟩⟩

--#check L18

--#check @byCases

theorem L19 : ∀ (α:Type) (p:α → Prop) (r:Prop) (a:α), -- type α is not void !!!
  (∃ (x:α), p x → r) ↔ (∀ (x:α), p x) → r :=
  fun α p r a => ⟨
    fun ⟨x,H⟩ H' => H (H' x),
    fun H => Or.elim (em (∀ x, p x))
      (fun H' => ⟨a, fun P => H H'⟩)  -- need 'a' here
      (fun H' => byContradiction
        (fun H'' => H'
          (fun x => byContradiction
            (fun P => H'' ⟨x,
              (fun Q => False.elim (P Q))⟩))))⟩

--#check L19

theorem L20 : ∀ (α:Type) (p:α → Prop) (r:Prop) (a:α),  -- type α is not void !!!
  (∃ (x:α), r → p x) ↔ (r → ∃ (x:α), p x) :=
  fun α p r a => ⟨
    fun ⟨x,H⟩ R => ⟨x, H R⟩
  ,
    fun H => Or.elim (em r)
      (fun R =>
        (have H' : ∃ x, p x := H R;
          Exists.elim H'
            (fun b P => ⟨b, fun _ => P⟩)))
      (fun R => ⟨a, fun R' => False.elim (R R')⟩)⟩

--#check L20


theorem L21 : ∀ (α:Type) (p q:α → Prop),
  (∀ (x:α), p x ∧ q x) ↔ (∀ (x:α), p x) ∧ (∀ (x:α), q x) :=
  fun α p q =>
  ⟨ -- =>
    fun (H : ∀ (x:α), p x ∧ q x) =>
      ⟨show ∀ (x:α), p x from
        fun x => show p x from (And.left (H x))
      ,
      show ∀ (x:α), q x from
        fun x => show q x from (And.right (H x))
      ⟩
  , -- <=
    fun ⟨H1,H2⟩ => show ∀ (x:α), p x ∧ q x from
      fun x => ⟨H1 x, H2 x⟩
  ⟩

--#check L21


theorem L22 : ∀ (α:Type) (p q:α → Prop),
  (∀ (x:α), p x → q x) → (∀ (x:α), p x) → (∀ (x:α), q x) :=
  fun α p q (H1 : ∀ x, p x → q x) (H2 : ∀ x, p x) =>
    show ∀ x, q x from
      fun x => (H1 x) (H2 x)

--#check L22

theorem L23 : ∀ (α:Type) (p q:α → Prop),
  (∀ (x:α), p x) ∨ (∀ (x:α), q x) → ∀ (x:α), p x ∨ q x :=
  fun α p q H => Or.elim H
    (fun H1 x => Or.intro_left  _ (H1 x))
    (fun H1 x => Or.intro_right _ (H1 x))

--#check L23

theorem L24 : ∀ (α:Type) (p q:α → Prop) (r:Prop) (a:α),
  (∀ (x:α), r) ↔ r :=
  fun α p q r a =>
  ⟨
    fun H => H a
  ,
    fun H _ => H
  ⟩

--#check L24

theorem L25 : ∀ (α:Type) (p:α → Prop) (r:Prop),
  (∀ (x:α), p x ∨ r) ↔ (∀ (x:α), p x) ∨ r :=
  fun α p r =>
  ⟨ show (∀ (x:α), p x ∨ r) → (∀ (x:α), p x) ∨ r from
    fun (H:∀ x, p x ∨ r) =>
    show (∀ (x:α), p x) ∨ r from
    Or.elim (em r)
      (fun R:r => Or.intro_right _ R)
      (fun nonR:¬r => Or.intro_left _
        (show ∀ (x:α), p x from
          fun x:α => show p x from
            Or.elim (H x)
              (fun (this : p x) => this)
              (fun (this : r) => False.elim (nonR this))))
  ,
  show (∀ (x:α),p x) ∨ r → ∀ (x:α), p x ∨ r from
  fun H:(∀ (x:α), p x) ∨ r =>
  show ∀ (x:α), p x ∨ r from
  Or.elim H
    (fun (this : ∀ (x:α), p x) => show ∀ (x:α), p x ∨ r from
      fun (x:α) => show p x ∨ r from
        Or.intro_left _ (this x))
    (fun R:r => show ∀ (x:α), p x ∨ r from
      fun (x:α) => show p x ∨ r from
        Or.intro_right _ R)
  ⟩

theorem L26 : ∀ (α:Type) (p:α → Prop) (r:Prop),
  (∀ (x:α), r → p x) ↔ (r → ∀ (x:α), p x) :=
  fun α p r =>
  ⟨
    fun H R x => H x R
  ,
    fun H x R => H R x
  ⟩


--#check L26