import BMHead
/-! Below the short prefix, keep an arbitrary initial term followed
by an anchor with a temporary cap and the rest of the generator. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace HeadSupply

theorem wait (w : HeadSupply P G) (hj : 0 < j) :
    Delay (G.take G.root) P.lower (P.pump j).lower G.root G.top (j*P.w) P.top :=
  ⟨w.same.trans (w.pos.low_common w.high).flip,w.prefix,
    by rw [←w.len];exact w.pos.seam_slide w.mp j,
    Nat.mul_pos hj w.pos.wpos,w.high,G.top_le⟩

theorem hat [R : Rank h] (w : HeadSupply P G) (hj : 0 < j) :
    ∃ K, Slide G K G.root (j*P.w) (G.top+1) ∧
      K.take (G.root+j*P.w) = (G.take G.root).hat (P.pump j).lower G.top ∧
      K.Marked ∧ K ≺ʳ P := by
  have h := w.wait hj
  have e := Nat.le_of_lt w.live.lt
  obtain ⟨K,b,old⟩ := h.slide.lift (Q := G) (Nat.le_refl _) (Nat.le_of_eq w.prefix.symm) e
    (by rw [take_take,Nat.min_self])
  rw [take_all _ (Nat.le_of_eq h.n)] at old
  have mh := h.marked (w.mg.take _) (w.mp.pump w.pos j).lower_table
  have mk := b.rebase.marked w.mg (by rw [old];exact mh)
  refine ⟨K,b,old,mk,?_⟩
  obtain ⟨Y,Z,k,f,my,offer,yp,zg,za⟩ := w.data
  have d := w.pos.pump_n j
  apply offer.delay my w.mp mk yp za (j := j)
  · rw [w.len];exact h
  · rw [d,w.len];exact zg.slide b (Nat.le_refl _)
  rw [d,w.len,old]

theorem entry (w : HeadSupply P G) (hj : 0 < j)
    (_b : Slide G Q G.root (j*P.w) (G.top+1))
    (old : Q.take (G.root+j*P.w) = (G.take G.root).hat (P.pump j).lower G.top) :
    Pre (P.expand j) Q ∧ Q.p (G.root+j*P.w) G.top = G.root ∧
      ∀ r, 0 < r → r ≤ G.top → Q.p (G.root+j*P.w) r = G.root := by
  have h := w.wait hj
  have pr : Pre ((G.take G.root).hat (P.pump j).lower G.top) Q := by
    rw [←old];exact Q.take_pre _
  have p : Pre (P.expand j) Q := by
    have e := h.common.drop
    rw [(w.pos.pump j).lower_drop,←w.pos.expand] at e
    rw [←e];exact (take_pre _ _).trans pr
  have tip : ∀ r, 0 < r → r ≤ G.top → Q.p (G.root+j*P.w) r = G.root := by
    intro r hr hs
    rw [←pr.eq (by rw [h.n];omega : G.root+j*P.w ≤ ((G.take G.root).hat (P.pump j).lower G.top).n),
      h.low hr hs]
  exact ⟨p,tip _ w.live (Nat.le_refl _),tip⟩

end HeadSupply
end BM.Table
