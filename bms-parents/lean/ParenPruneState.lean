import ParenInnerLayout
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

theorem Pruning.innerState (w : Pruning P x Y Z C G d d f) (old : MarkedState P f c' N)
    (fx : f G.root=x) : InBounds (P.lop (G.root-1) (G.root-1+d*G.w)) N := by
  have ax := w.anchor
  have a := w.stage.live.pos
  have n := w.le
  obtain ⟨i,ia,start,fi,b⟩ := old.tended.covers a (by omega) fx
  have i0 := b.pos
  have l := w.innerRoot b ia
  let Q := P.lop (G.root-1) (G.root-1+d*G.w)
  let U := P.rowFront x G d
  have slot := w.wall.lop w.mp
  have m := slot.shortMark w.mp
  have pre : Pre U Q := w.visible w.row slot
  have r : ProjectPart P Q x Y (P.take x) U C G d :=
    ⟨w.toGateSource,w.rowView w.row,.refl _,pre,w.rowLocal w.row⟩
  have h := r.width
  have v := w.endV
  have cut := slot.recut w.mp (by omega : G.root-1+d*G.w≤x)
    (by omega : x+(G.root-1)=U.n+(G.root-1+d*G.w)) (b.wall.mono (by omega) (by omega))
  have g := w.rowCritical w.row
  have fit := w.input.innerFit w.toGateSource b ia fi
  have bed := r.innerBed b ia rfl (g.left.transmit r.projected.fresh)
    (r.projected.oldScreen pre ia fit g) m cut (by omega)
  apply cut.hinge.parallel.withinBlock old m (by omega) (Nat.le_of_lt r.ux) start fi b bed
  have v0 : Provenance P Q (G.root-1) (G.root-1) :=
    ⟨fun _ h e => False.elim (by omega),fun _ _ h e => False.elim (by omega)⟩
  apply Layout.unchanged old (by omega) start
  · intro j hj n _ past
    exact slot.earlierBed w.mp (w.toFocus.prior (by omega)) (Nat.le_trans (start hj n) (by omega)) past
  intro j hj n
  exact (slot.fringe w.mp).earlyAux v0 hj (by omega)

theorem Pruning.state (w : Pruning P x Y Z C G d k f) (old : MarkedState P f c' N) :
    InBounds (P.lop (G.root-1) (G.root-1+k*G.w)) N := by
  have fx := w.limit old.tended
  have kd := w.boundK
  by_cases e : k=d ∧ f G.root=x
  · obtain ⟨rfl,eq⟩ := e
    exact w.innerState old eq
  exact (w.wall.lop w.mp).delete_state old (w.before (by have := w.anchor;omega))
    (w.clean old.tended (by omega))

theorem FreeCrack.deleted (w : FreeCrack P x j x f) (old : MarkedState P f c' N) :
    InBounds (P.patchGap x j x) N := by
  rw [patchGap,if_pos rfl]
  exact (w.firstCut.2.2.lop w.mp).delete_state old (w.before w.firstCut.1)
    (fun _ hi e => Nat.le_sub_one_of_lt (w.free hi (by have := w.pos;omega)))

end BM.Table
