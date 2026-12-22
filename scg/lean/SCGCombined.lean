import SCGSchemeSim

namespace SCG.Graph
noncomputable section
open Pattern
open scoped Classical
variable {A B C : Type} {X : B → Type} [∀ b, Fintype (X b)]
namespace Combined
variable {P : Drum.Palette A} {D : Kit X}
def Space (P : Drum.Palette A) (_D : Kit X) : A ⊕ B → Type
  | .inl a => P.Space a
  | .inr b => X b

instance (P : Drum.Palette A) (D : Kit X) : ∀ x, Fintype (Space P D x)
  | .inl a => inferInstanceAs (Fintype (P.Space a))
  | .inr b => inferInstanceAs (Fintype (X b))

def kit (P : Drum.Palette A) (D : Kit X) : Kit (Space P D) where
  part
    | .inl a => P.kit.part a
    | .inr b => D.part b
  up
    | .inl a => P.kit.up a
    | .inr b => D.up b
  pin
    | .inl a => P.kit.pin a
    | .inr b => D.pin b
  openAt
    | .inl a => P.kit.openAt a
    | .inr b => D.openAt b
  full
    | .inl a => P.kit.full a
    | .inr b => D.full b
  cyclic
    | .inl a => P.kit.cyclic a
    | .inr b => D.cyclic b
  free
    | .inl a => P.kit.free a
    | .inr b => D.free b
  separate
    | .inl a => P.kit.separate a
    | .inr b => D.separate b
  distinguish
    | .inl a => P.kit.distinguish a
    | .inr b => D.distinguish b

def control : A ⊕ B → Prop
  | .inl _ => True
  | .inr _ => False

def marked (P : Drum.Palette A) (D : Kit X) : Marked (kit P D) control where
  edge
    | .inl a,_ => P.rung a
    | .inr _,h => False.elim h
  pin
    | .inl a,_,b => (P.marked fun _ => True).pin a trivial b
    | .inr _,h,_ => False.elim h
  close
    | .inl a,_ => P.central_near a
    | .inr _,h => False.elim h
  rigid
    | .inl a,.inl b,_,_,_ => P.rung_rigid a b
    | .inr _,_,h,_,_ => False.elim h
    | _,.inr _,_,h,_ => False.elim h

structure Distinct (P : Drum.Palette A) (D : Kit X) : Prop where
  forward : ∀ a b, ¬(P.control a).Top (D.part b)
  back : ∀ b a, ¬(D.part b).Top (P.control a)

namespace Distinct
variable {x y : A ⊕ B} {k l : ℕ}

theorem colour (m : Distinct P D) (h : ((kit P D).part x).Top ((kit P D).part y)) :
    x.getLeft? = y.getLeft? := by
  rcases x with a|b <;> rcases y with c|d
  · exact congrArg some (P.reflects (a := a) (b := c) h)
  · exact (m.forward _ _ h).elim
  · exact (m.back _ _ h).elim
  rfl

theorem safe (m : Distinct P D) (a : control x) : Scheme.Safe (kit P D) x := by
  intro y g t k u w
  rcases x with x|x
  · rcases y with y|y
    · have h := P.label (a := x) (b := y) (g := g) t (k := k) u (l := none)
        (by intro _ e; contradiction) w
      contradiction
    exact m.forward x y ⟨g,⟨t⟩⟩
  exact (show False from a).elim

theorem pins (m : Distinct P D) (a : control x)
    {g : Space P D x → Space P D y}
    (t : Routing ((kit P D).part x) ((kit P D).part y) g)
    (u : (kit P D).openAt x k) (v : (kit P D).openAt y l)
    (e : g ((kit P D).pin x k) = (kit P D).pin y l) : l = k := by
  rcases x with x|x
  · rcases y with y|y
    · exact Option.some.inj (P.label (a := x) (b := y) (g := g) t u
        (l := some l) (by rintro z h; obtain rfl := Option.some.inj h; exact v) e)
    exact (m.forward _ _ ⟨g,⟨t⟩⟩).elim
  exact (show False from a).elim
end Distinct

#print axioms marked
#print axioms Distinct.pins

end Combined
end
end SCG.Graph
