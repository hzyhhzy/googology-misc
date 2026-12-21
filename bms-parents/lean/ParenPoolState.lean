import ParenPoolLayout
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

theorem Pooling.join (w : Pooling P x Y Z C G d f) (v : Tended P f) :
    PoolJoin P (P.stitch (P.rowFront x G d) x) (P.rowFront x G d)
      (G.root-1) (G.root-1+d*G.w) x f := by
  have pos := w.stage.live.pos
  have lt := w.stage.lt;have endV := w.endV
  have e := Nat.sub_add_cancel pos
  have g : G.root-1+d*G.w+1=G.root+d*G.w := by omega
  have z := w.patch
  have c := z.slot.flip.detached
  refine ⟨w.mp,z.mq,by omega,by omega,by rw [e];exact w.cut,by rw [e];exact w.cap,
    z.place,by rw [e];exact c.wall,?_,(w.rowSeries w.row).cut,by rw [g];exact z.copyUsed,?_⟩
  · rw [e]
    intro i r hi n hr h
    have a := c.safe hi n (by omega : 0<r) (by rw [h];exact c.base)
    rw [h,Safe,w.row] at a
    omega
  rw [e]
  have := v.soon pos lt w.le w.free w.toCopy
  omega

theorem Pooling.state (w : Pooling P x Y Z C G d f) (old : MarkedState P f c' N) :
    InBounds (P.stitch (P.rowFront x G d) x) N := by
  have z := w.patch
  have y := w.join old.tended
  have l := z.prefixLayout old (Nat.le_refl _) (z.startAt old.tended w.free)
  apply z.slot.hinge.parallel.reuse old z.mq (y.outer old.tended) (y.layout old l) y.places
  intro i _ _
  simp only [joinColors,id];split <;> rfl

theorem GateEdit.state (e : GateEdit P x f Q) (old : MarkedState P f c' N) : InBounds Q N := by
  cases e with
  | trim w => exact w.state old
  | merge w => exact w.state old
  | project w => exact w.state old

variable [R : Rank h]
include R
theorem Change.state (e : Change P x f Q) (old : MarkedState P f c' N) : InBounds Q N :=
  e.elim (fun b => b.state old) (fun b => b.state old)

theorem InBounds.next (v : InBounds P N) (bad : ¬P.Standard) :
    InBounds P.markedStep N ∧ Advance P P.markedStep := by
  obtain ⟨f,c,old⟩ := v
  have e := old.tended.step old.mark bad
  exact ⟨e.state old,e.progress⟩

end BM.Table
