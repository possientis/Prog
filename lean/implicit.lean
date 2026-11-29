namespace hidden
variable {α : Type} (r : α → α → Prop)

def reflexive : Prop := ∀ (a : α), r a a

--#check @reflexive
--#print reflexive

def symmetric : Prop := ∀ {a b : α}, r a b → r b a

--#check @symmetric
--#print symmetric

def transitive : Prop := ∀ {a b c : α}, r a b → r b c → r a c

--#check @transitive
--#print transitive

def euclidean : Prop := ∀ {a b c : α}, r a b → r a c → r b c

--#check @euclidean
--#print euclidean

theorem T1 : reflexive r → euclidean r → symmetric r :=
  fun R E a b hab => by
    apply E
    · exact hab
    · apply R

--#check T1

end hidden
