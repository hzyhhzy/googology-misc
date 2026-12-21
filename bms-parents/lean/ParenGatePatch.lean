import ParenWeakState
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


structure GatePatch (P Q : Table h) (x : Nat) (Y Z U C G : Table h)
    (d p : Nat) (f : Nat → Nat) : Prop extends ProjectPart P Q x Y Z U C G d where
  input : GateInput P x f Y
  sourceZ : Z=P.take x ∨ Z=Y.selectColumn C G d
  send : Transmitted Z U G.root G.top
  slot : Slot P Q G.root G.top p U.n
  px : p≤x
  fp : f G.root≤p
  prev : p<x → p=P.prevWall G.root x
  close : Wall P G.root x → Z=P.take x → p=x
  used : G.top=1 → P.trimCount G d=0

theorem Casting.patch (w : Casting P x Y Z C G d p f) :
    GatePatch P (P.stitch (Z.quotient G d) p) x Y Z (Z.quotient G d) C G d p f := by
  refine ⟨w.part,w.input,?_,w.pilot.transmit,w.slot.toSlot,w.px,w.free,?_,?_,fun h => (w.row h).1⟩
  · rw [w.choice,selectMarked];split <;> simp
  · intro h
    rcases w.how with ⟨_,_,eq⟩|⟨eq,_⟩
    · omega
    exact eq
  intro c e
  rcases w.how with ⟨_,_,eq⟩|⟨_,g⟩
  · exact eq
  exact False.elim (Nat.not_le_of_lt (g.resolve_left (fun a => a e))
    (nextWall_le c w.pos (Nat.le_refl _)))

theorem Pooling.patch (w : Pooling P x Y Z C G d f) :
    GatePatch P (P.stitch (P.rowFront x G d) x) x Y (P.take x) (P.rowFront x G d) C G d x f := by
  refine ⟨w.part,w.input,.inl rfl,(w.rowCritical w.row).left.transmit w.part.projected.fresh,
    ?_,Nat.le_refl _,Nat.le_of_lt w.free,fun t => False.elim (by omega),fun _ _ => rfl,fun _ => w.count⟩
  have c : Capped P G.root G.top x := by rw [w.row];exact w.cap
  exact (w.cut.detached w.mp c).slot w.part.an (fun {_ _} h => w.part.oldRoot h)

namespace GatePatch
variable (w : GatePatch P Q x Y Z U C G d p f)
include w

theorem mq : Q.Marked :=
  w.slot.flip.marked w.mp (by rw [w.place.take_eq];exact w.projected.fresh)

theorem fringe : Fringe P Q (G.root-1) G.root p U.n := by
  have e := w.slot.hinge
  have eq := Nat.sub_add_cancel w.stage.live.pos
  rw [←eq] at e
  have g := e.fringe w.mp w.mq
  rw [eq] at g;exact g

theorem usedBy : ∃ y, x≤y ∧ y≤P.n ∧ Chain P 1 y G.root := by
  have a : 0<G.top := w.stage.live
  rcases Nat.eq_or_lt_of_le a with eq|lt
  · obtain ⟨y,h,n,c⟩ := w.noTrim eq.symm (w.used eq.symm)
    exact ⟨y,Nat.le_of_lt h,n,c⟩
  exact ⟨x,Nat.le_refl _,w.le,w.toAnchor lt⟩

theorem rootUsed : ¬Auxiliary P G.root := by
  obtain ⟨y,h,n,c⟩ := w.usedBy
  exact fun a => a.leaf (Nat.lt_of_lt_of_le w.anchor h) n c

theorem startAt (old : Tended P f) (free : f G.root<x) : Start f G.root := by
  obtain ⟨y,h,n,c⟩ := w.usedBy
  intro i hi n0
  have := w.stage.live.pos;have := w.anchor
  have g := old.mono hi (by omega : i≤G.root) (by omega)
  exact Nat.le_sub_one_of_lt (old.soon hi (by omega : i<G.root) n (by omega) c)

theorem beyond (l : Wall P G.root j) (pj : p<j) : x≤j := by
  apply Nat.le_of_not_gt;intro e
  have := w.prev (by omega);have := prevWall_ge l e;omega

end GatePatch

end BM.Table
