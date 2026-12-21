import ParenClosedBlocks
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The right branch hands the ordinary witness to the projection
algorithm. The left branch is a complete edit of the input. -/
def skipPlan (P : Table h) (x b m u : Nat) : Table h ⊕ Table h :=
  let p := P.prevWall b x
  if x<P.nextWall b x ∨ m<(P.take x).top then .inl (P.aim b m u p)
  else if P.p x 1=b then .inl (P.aim b m u x)
  else
    let t := P.land b m u
    if P.inheritAt b m t=P.take b then
      if (P.inheritAt x m b).standardB then .inl (P.returnStep x b m u t)
      else .inr (P.inheritAt x m b)
    else .inl (P.stitch (P.inheritAt b m t) p)

def opening (P : Table h) (x : Nat) : Table h ⊕ Table h :=
  if (P.take x).Ordinary then .inr (P.take x)
  else if P.gapStart x=0 then
    let m := P.missRow x
    P.skipPlan x (P.missed x m) m (P.p x m)
  else
    let j := P.gapStart x-1
    .inl (P.patchGap x j (P.prevWall j x+1))

/-- The proof records which side conditions apply to the edit.
The private block ends play no part in the computation. -/
inductive OpenEdit (P : Table h) (x : Nat) (f : Nat → Nat) : Table h → Prop
  | crack {j b : Nat} : FreeCrack P x j b f → OpenEdit P x f (P.patchGap x j b)
  | active {b m u p l : Nat} : FreeSkip P x b m u f → Segment P b x p l →
      x<l ∨ m<(P.take x).top → p=P.prevWall b x → OpenEdit P x f (P.aim b m u p)
  | direct {b m u p : Nat} : FreeSkip P x b m u f → Segment P b x p x →
      (P.take x).top=m → P.p x 1=b → p=P.prevWall b x → OpenEdit P x f (P.aim b m u x)
  | higher {b m u p t : Nat} : FreeSkip P x b m u f → Segment P b x p x →
      Landing P x b m u t → t=P.land b m u → P.inheritAt b m t≠P.take b → p=P.prevWall b x →
      OpenEdit P x f (P.stitch (P.inheritAt b m t) p)
  | last {b m u t : Nat} : FreeSkip P x b m u f → ReturnCase P x b m u t →
      OpenEdit P x f (P.returnStep x b m u t)

inductive GateInput (P : Table h) (x : Nat) (f : Nat → Nat) : Table h → Prop
  | plain : Focus P x → (P.take x).Ordinary → GateInput P x f (P.take x)
  | lower {b m u t : Nat} : FreeSkip P x b m u f → Wall P b x → Landing P x b m u t →
      P.inheritAt b m t=P.take b → ¬(P.inheritAt x m b).Standard → GateInput P x f (P.inheritAt x m b)

def PlanOK (P : Table h) (x : Nat) (f : Nat → Nat) : Table h ⊕ Table h → Prop
  | .inl Q => OpenEdit P x f Q
  | .inr Y => GateInput P x f Y

variable [R : Rank h]

theorem OpenEdit.progress (e : OpenEdit P x f Q) : Advance P Q := by
  cases e with
  | crack w => exact w.change
  | active w z g eq =>
    have d := w.aimed z (by rw [eq];exact w.capped)
    exact ⟨d.mq,d.up.lex,w.high z d g⟩
  | direct w z ht e eq =>
    exact w.direct z ht (by rw [eq];exact w.capped) e
  | higher w z d _ n eq =>
    exact d.change z (by rw [eq];exact w.capped) n
  | last _ d => exact d.progress

theorem GateInput.source (e : GateInput P x f Y) :
    GateSource P x Y Y.critical Y.maker (Y.critical.copies Y.maker) := by
  cases e with
  | plain w o => exact .build w (.refl _) (P.take_p (Nat.le_refl _) _) o w.bad
  | lower w _ d same bad => exact .build w.toFocus (d.fall same) (w.lowerCrown.under w.row) w.lowerOrd bad

end BM.Table
