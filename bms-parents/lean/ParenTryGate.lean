import ParenMarkedStep
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A trial may decline a move. The caller can always restart the
total procedure on the original input. -/
def Probe [Rank h] (P : Table h) : Option (Table h) → Prop
  | none => True
  | some Q => Advance P Q

/-- Test just the incoming references needed by the selected projection. -/
def tryGate (P : Table h) (x : Nat) (Y C G : Table h) (d : Nat) : Option (Table h) :=
  let k := P.trimCount G d
  let Z := Y.selectColumn C G d
  let U := Z.quotient G d
  if G.top=1 ∧ 0<k then some (P.lop (G.root-1) (G.root-1+k*G.w))
  else if P.guarded G.root G.top x then none
  else if G.top=1 ∧ Wall P G.root x then some (P.stitch (P.rowFront x G d) x)
  else if 1<G.top ∧ Z=P.take x ∧ Wall P G.root x then some (P.stitch U x)
  else if P.guarded G.root G.top (P.prevWall G.root x) then none
  else some (P.stitch U (P.prevWall G.root x))

def tryProject (P : Table h) (x : Nat) (Y : Table h) :=
  P.tryGate x Y Y.critical Y.maker (Y.critical.copies Y.maker)

variable [R : Rank h]

theorem GateSource.tryGate (w : GateSource P x Y C G d) :
    Probe P (P.tryGate x Y C G d) := by
  have f := w.normal
  have a := w.stage.live.pos
  have t : 0<G.top := w.stage.live
  unfold Table.tryGate
  dsimp only
  split
  · rename_i e
    exact w.delete e.1 e.2 (lastHit.le _ _) (of_decide_eq_true (lastHit.hit e.2))
  split
  · trivial
  rename_i l
  have cap := (unguarded a).mp (Bool.eq_false_iff.mpr l)
  split
  · rename_i e
    rw [e.1] at cap
    exact w.low e.1 e.2 cap
  rename_i tight
  split
  · rename_i e
    exact f.closed e.1 e.2.2 e.2.1 cap
  rename_i hi
  split
  · trivial
  rename_i q
  have z := P.segment w.anchor w.le
  apply f.active z _ ((unguarded a).mp (Bool.eq_false_iff.mpr q))
  by_cases e : Y.selectColumn C G d=P.take x
  · right
    exact Nat.lt_of_le_of_ne z.le fun eq => by
      have wall := z.right
      rw [←eq] at wall
      exact hi ⟨by have : G.top≠1 := fun b => tight ⟨b,wall⟩;omega,e,wall⟩
  exact .inl e

theorem Focus.tryProject (w : Focus P x) (via : Fall (P.take x) Y)
    (one : Y.p x 1=P.p x 1) (o : Y.Ordinary) (bad : ¬Y.Standard) :
    Probe P (P.tryProject x Y) :=
  (GateSource.build w via one o bad).tryGate

end BM.Table
