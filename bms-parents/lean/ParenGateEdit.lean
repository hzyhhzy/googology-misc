import ParenTended
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- At row one, delete the largest free initial run of siblings.
If it is empty, merge the last sibling with the old root when
all remaining incoming edges are at row one and the cut is closed. -/
def gateStep (P : Table h) (x : Nat) (Y C G : Table h) (d : Nat) :=
  let k := P.trimCount G d
  let Z := P.selectMarked x Y C G d
  let U := Z.quotient G d
  if G.top=1 ∧ 0<k then P.lop (G.root-1) (G.root-1+k*G.w)
  else if G.top=1 ∧ Wall P G.root x then P.stitch (P.rowFront x G d) x
  else if 1<G.top ∧ Z=P.take x ∧ Wall P G.root x then P.stitch U x
  else P.stitch U (P.prevWall G.root x)

structure Pruning (P : Table h) (x : Nat) (Y Z C G : Table h) (d k : Nat) (f : Nat → Nat)
    : Prop extends Journey P x Y Z C G d f where
  row : G.top=1
  count : k=P.trimCount G d
  posK : 0<k
  boundK : k≤d
  wall : Wall P (G.root-1) (G.root-1+k*G.w)

structure Pooling (P : Table h) (x : Nat) (Y Z C G : Table h) (d : Nat) (f : Nat → Nat)
    : Prop extends Journey P x Y Z C G d f where
  row : G.top=1
  count : P.trimCount G d=0
  cut : Wall P G.root x
  cap : Capped P G.root 1 x
  free : f G.root<x

structure Casting (P : Table h) (x : Nat) (Y Z C G : Table h) (d p : Nat) (f : Nat → Nat)
    : Prop extends Journey P x Y Z C G d f where
  cut : Wall P G.root p
  cap : Capped P G.root G.top p
  free : f G.root≤p
  row : G.top=1 → P.trimCount G d=0 ∧ ¬Wall P G.root x
  how : (1<G.top ∧ Z=P.take x ∧ p=x) ∨
    (p=P.prevWall G.root x ∧ (Z≠P.take x ∨ x<P.nextWall G.root x))

inductive GateEdit (P : Table h) (x : Nat) (f : Nat → Nat) : Table h → Prop
  | trim {Y Z C G : Table h} {d k : Nat} : Pruning P x Y Z C G d k f →
      GateEdit P x f (P.lop (G.root-1) (G.root-1+k*G.w))
  | merge {Y Z C G : Table h} {d : Nat} : Pooling P x Y Z C G d f →
      GateEdit P x f (P.stitch (P.rowFront x G d) x)
  | project {Y Z C G : Table h} {d p : Nat} : Casting P x Y Z C G d p f →
      GateEdit P x f (P.stitch (Z.quotient G d) p)

theorem Casting.px (w : Casting P x Y Z C G d p f) : p≤x := by
  rcases w.how with ⟨_,_,e⟩|⟨e,_⟩
  · rw [e];exact Nat.le_refl _
  rw [e];exact Nat.le_of_lt (P.prevWall_spec w.anchor w.le).1

theorem Casting.slot (w : Casting P x Y Z C G d p f) :
    Exchange P (P.stitch (Z.quotient G d) p) (Z.quotient G d) G.root G.top p :=
  w.exchange w.px w.cut w.cap

variable [R : Rank h]
theorem Casting.progress (w : Casting P x Y Z C G d p f) :
    Advance P (P.stitch (Z.quotient G d) p) := by
  rcases w.how with ⟨s,e,rfl⟩|⟨rfl,h⟩
  · exact w.closed s w.cut e w.cap
  exact w.active (P.segment w.anchor w.le) h w.cap

theorem GateEdit.progress (e : GateEdit P x f Q) : Advance P Q := by
  cases e with
  | trim w => exact w.delete w.row w.posK w.boundK w.wall
  | merge w => exact w.low w.row w.cut w.cap
  | project w => exact w.progress

end BM.Table
