universe u v

-- These deliberate abstract declarations reproduce the quotient interface;
-- `constant` is spelled `axiom` in Lean 4. No computational rule is assumed.
axiom quot2 : ∀ {α : Sort u}, (α → α → Prop) → Sort u
--#check @quot2
--#check @Quot

axiom quot2.mk : ∀ {α : Sort u} (r : α → α → Prop), α → quot2 r
--#check @quot2.mk
--#check @Quot.mk

axiom quot2.ind : ∀ {α : Sort u} {r : α → α → Prop} {β : quot2 r → Prop},
  (∀ (a : α), β (quot2.mk r a)) → ∀ (q : quot2 r), β q
--#check @quot2.ind
--#check @Quot.ind

axiom quot2.lift : ∀ {α : Sort u} {r : α → α → Prop} {β : Sort u} (f : α → β),
  (∀ a b, r a b → f a = f b) → quot2 r → β
--#check @quot2.lift
--#check @Quot.lift

theorem lift_compute : ∀ {α : Sort u} {r : α → α → Prop} {β : Sort u} (f : α → β)
  (H : ∀ a b, r a b → f a = f b) (x : α), Quot.lift f H (Quot.mk r x) = f x := by
  intro α r β f H x
  rfl

axiom quot2.sound : ∀ {α : Type u} {r : α → α → Prop} {a b : α},
  r a b → quot2.mk r a = quot2.mk r b
--#check @quot2.sound
--#check @Quot.sound
