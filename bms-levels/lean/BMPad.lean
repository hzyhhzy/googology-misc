import BMEdited
/-! A witness for the direction from the shortened matrix into the old one.
If its terminal column is actual, duplicate the prefix to the next citation.
Otherwise insert the strictly smaller sibling. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure Pad (P U : Table h) (a s b : Nat) : Prop where
  witness : ∃ X Y f, Pre X P ∧ Fall X Y ∧ Twig X b ∧ Twig Y b ∧
    X.p (b+1) 1 = Y.p (b+1) 1 ∧ (X = Y → X.n < P.n ∧ Chain P 1 (X.n+1) (b+1)) ∧
    Image U Y a s f

theorem Pad.low [R : Rank h] (w : Pad P U a s b)
    (slot : Slot P Q a s b U.n) (fresh : Pre U Q)
    (o : P.Ordinary) (mq : Q.Marked) : Q ≼ʳ P := by
  obtain ⟨X,Y,f,x,d,tx,ty,first,cont,im⟩ := w.witness
  have bl := tx.pos
  have xl := x.le
  have ox := o.pre x
  have oy := d.plain ox
  have pre : P.take b = Y.take b := (x.small (Nat.le_of_lt bl)).symm.trans (d.common.prefixEq bl)
  have ep : Pre (P.take b) Y := by rw [pre];exact Y.take_pre b
  have eq := insert_slot ep (by omega)
  have mp := insert_marked ep (by omega) oy.marked o.marked
  have eqa : Y.insert P b ≈ʳ P := by
    by_cases e : X = Y
    · obtain ⟨lt,path⟩ := cont e
      rw [←e,←x.take_eq]
      exact (duplicate o.marked bl lt path).rank
    have sib : Sibling Y X b :=
      ⟨(d.common.prefixEq bl).symm,ox.marked,ty,tx,first.symm,
        fun _ hi hi' => ty.earlier oy hi hi',d.desc,e⟩
    apply Sibling.absorb (b := X.n) _ eq o.marked xl
    rw [(Y.insert_pre P b).take_eq,x.take_eq]
    exact sib
  have eqb := (eq.restrict slot.left (same_pre eq.common slot.left) slot.detached).trans slot
  apply Weak.trans _ eqa.1
  apply eqb.flip.image (f := f) mq mp
  rw [fresh.take_eq,(Y.insert_pre P b).take_eq];exact im

theorem Branch.twig (w : Branch P a P.n b) : Twig P (b-1) := by
  have := w.gt
  refine ⟨by have := w.path.le;omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  exact w.path

theorem Action.pad (w : Action P X Z C G d) (active : P.Active X Z G d) :
    Pad P (Z.quotient G d) G.root G.top (P.retain X Z G d) := by
  have existsY : ∃ Y, Fall X Y ∧ Stage Y C G d ∧ Z.quotient G d = Y.quotient G d ∧
      (X = Y → P.Continues X G) := by
    by_cases seam : G.root+d*G.w < X.n ∧ Z.Slips G.root (G.root+d*G.w) G.top
    · obtain ⟨z,eq,hi⟩ := w.z.slip (by rw [←w.n];exact seam.1) seam.2
      have l : Z.Live := Nat.lt_trans (Nat.succ_pos _) hi
      refine ⟨Z.lower,w.via.trans (.lower l),z,eq,?_⟩
      intro e
      exact False.elim (w.via.desc.noLess (by rw [e];exact l.lower_diff.lex))
    refine ⟨Z,w.via,w.z,rfl,?_⟩
    intro e
    exact (active.resolve_left (Classical.not_not.mpr e.symm)).resolve_left seam
  obtain ⟨Y,fy,zy,qy,eq⟩ := existsY
  have tx := w.marked_tree w.highRow w.toStage
  have ty := w.marked_tree w.highRow zy
  have be := Nat.sub_add_cancel (show 1 ≤ P.childStart X G from by have := tx.gt;omega)
  rw [retain,if_pos active,qy]
  refine ⟨X,Y,_,w.beginX,fy,tx.twig,ty.twig,?_,?_,zy.image⟩
  · rw [be,tx.edge,ty.edge]
  intro e
  rw [be]
  exact ⟨(eq e).1,w.cut.cont w.original (eq e).1 (eq e).2⟩

theorem Adjusted.low [R : Rank h] (w : Adjusted P Q X Z C G d) : Q ≼ʳ P := by
  by_cases e : P.Active X Z G d
  · exact (w.pad e).low w.slot w.fresh w.original w.ordinaryQ.marked
  exact w.plain e

end BM.Table
