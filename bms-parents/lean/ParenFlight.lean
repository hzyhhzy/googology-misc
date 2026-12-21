import ParenPilot
/-!
Keep a copy of the selected witness. When the crossed
interval ends at x its final column may change its first
parent, provided it still belongs to the same tree.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

variable [R : Rank h]

theorem Stored.fall (w : Stored P p X) (d : Fall X Y) (mp : P.Marked)
    (hp : p < X.n) (hi : p ≤ P.n) : Stored P p Y := by
  have f : Pre (P.take p) Y := by
    refine ⟨by rw [d.size,take_n];omega,?_⟩
    intro i hu r
    rw [d.old (by rw [take_n] at hu;omega : i < X.n)]
    exact w.pre.eq hu _
  have my := w.mark.desc d.desc
  have v := (insert_slot f hi).trans (insert_slot w.pre hi).flip
  refine ⟨f,my,Weak.trans ?_ w.rank⟩
  apply v.desc (insert_marked f hi my mp) (insert_marked w.pre hi w.mark mp)
  rw [(Y.insert_pre P p).take_eq,(X.insert_pre P p).take_eq]
  exact d.desc

theorem Flight.store (w : Flight P x Y Z C G d) (z : Segment P G.root x p l)
    (act : Z ≠ P.take x ∨ x<l) : Stored P p Z := by
  rcases Nat.eq_or_lt_of_le z.le with e|lt
  · subst l
    have ne := Ne.symm (act.resolve_right (Nat.lt_irrefl x))
    have hl := w.nz
    have h1 := z.gt
    have hv := w.bound z
    have xv := w.endV
    rcases Nat.eq_or_lt_of_le xv with eq|lt
    · exact w.store_fall w.nearest z.twig w.trail ne (w.first_head eq)
    have le : G.root+d*G.w ≤ Z.p x 1 := by
      have e := w.pilot.begins (by rw [w.nc];exact lt)
      rwa [hl] at e
    have int : ∀ i, p+1 < i → i ≤ Z.n → p < Z.p i 1 := by
      intro i hi hu
      rcases Nat.eq_or_lt_of_le hu with e|l
      · rw [e,hl];omega
      rw [w.past (by omega : i < x)]
      exact w.inside_span w.nearest z.twig hi (by omega)
    have prev := w.trail.common.flip.prefixEq (by omega : p < Z.n)
    have s : Sibling Z (P.take x) p :=
      ⟨prev,w.mp.take _,.of_chain (by omega) int,w.twig w.nearest z.twig,by
        rw [P.take_p (by omega : p+1 ≤ x),w.past (by omega : p+1 < x)],int,w.trail.desc,ne⟩
    have front : Pre (P.take p) Z := by
      rw [take_take,Nat.min_eq_right (by omega : p ≤ x)] at prev
      rw [←prev];exact Z.take_pre _
    have hp := Nat.le_trans (Nat.le_of_lt h1) w.le
    have slot := insert_slot front hp
    refine ⟨front,w.view.mark,?_⟩
    exact (s.rebased slot (insert_marked front hp w.view.mark w.mp) w.mp
      (by rw [(Z.insert_pre P p).take_eq];exact Rebase.id _ (by omega))
      (Rebase.id _ (by rw [w.len];omega)) w.le (fun _ _ => rfl)).1
  exact (Stored.span z.twig w.mp (Nat.le_of_lt z.gt) lt).fall w.trail w.mp
    (by rw [w.len];exact z.gt) (Nat.le_trans (Nat.le_of_lt z.gt) w.le)

omit R in
theorem Flight.improve (w : Flight P x Y Z C G d) :
    ∃ r, Diff P (Z.quotient G d) (Z.quotient G d).n r := by
  obtain ⟨r,z⟩ := w.view.raised
  have hi := w.view.extent.2.2
  rw [w.nz] at hi
  refine ⟨r,z.pos,Nat.le_trans (Nat.le_of_lt hi) w.le,z.right,
    fun j hj s => (w.past (Nat.lt_trans hj hi) s).symm.trans (z.cols _ hj _),
    fun s hs => (w.past hi s).symm.trans (z.rows _ hs),?_⟩
  rw [←w.past hi];exact z.lt

end BM.Table
