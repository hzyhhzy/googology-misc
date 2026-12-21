import ParenUse
/-!
Cut away the unused part. The last untouched column is j.
The first surviving root at b may already follow j, in which
case only the earlier replacement is needed.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {U V : Table h}

structure Advance [R : Rank h] (P Q : Table h) : Prop where
  mark : Q.Marked
  up : P ≺ₗ Q
  rank : P ≈ʳ Q

def lop (P : Table h) (j p : Nat) := P.stitch (P.take j) p

theorem Wall.lop (w : Wall P j p) (mp : P.Marked) :
    Slot P (P.lop j p) j h p j := (w.detach mp).delete

theorem Slot.shortMark (e : Slot P Q j h p j) (mp : P.Marked) : Q.Marked :=
  e.flip.marked mp (by rw [←e.common];exact mp.take _)

theorem Slot.deleteRank [R : Rank h] (e : Slot P Q j h p j)
    (mp : P.Marked) (st : (P.take p).Standard) (hp : p < P.n)
    (lt : j < p → P.p (j+1) 1 < P.p (p+1) 1) : P ≈ʳ Q := by
  rcases Nat.eq_or_lt_of_le e.left with eq|l
  · rw [e.exact_prefix eq];exact .refl _
  exact e.cross mp (e.shortMark mp) st l (by have := e.size;omega) (by rw [e.first hp];exact lt l)

theorem Hinge.earlierWall (e : Hinge P Q b s p b) (w : Wall P j (b-1))
    (lt : j < b) (hit : Q.p b 1 ≤ j) : Wall Q j (b-1) := by
  refine ⟨by omega,by have := e.ge;omega,?_⟩
  intro i hi hu hy
  by_cases eq : i = b
  · rw [eq];exact hit
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ i by omega)
  have hr := e.left
  have t := (e.tail (by omega : 0 < u) hu 1 (by omega)).symm.same (by omega)
  rw [t.1]
  exact w.edge (by omega) (by have := e.size;omega) (by omega)

structure Cracked (P U Q : Table h) (x j b p : Nat) : Prop extends Crack P x j b where
  mid : (b = x ∧ U = P ∧ p = x) ∨
    (b < x ∧ (∃ l, Segment P b x p l) ∧ Aimed P U b 1 (P.p x 1) p)
  out : Slot U Q j h (b-1) j

def patchGap (P : Table h) (x j b : Nat) :=
  if b = x then P.lop j (b-1)
  else (P.aim b 1 (P.p x 1) (P.prevWall b x)).lop j (b-1)

namespace Crack

theorem run (w : Crack P x j b)
    (cap : b < x → P.Capped b 1 (P.prevWall b x)) :
    ∃ U p, Cracked P U (P.patchGap x j b) x j b p := by
  unfold patchGap
  obtain ⟨jb,bx,wall⟩ := w.firstCut
  split
  · rename_i eq
    exact ⟨P,x,w,.inl ⟨eq,rfl,rfl⟩,wall.lop w.mp⟩
  have be : b < x := by omega
  have z := P.segment be w.le
  have e := w.raise be z (cap be)
  have v := e.toHinge.earlierWall wall jb (by rw [e.toU];exact w.left)
  exact ⟨_,_,w,.inr ⟨be,⟨_,z⟩,e⟩,v.lop e.mq⟩

end Crack

namespace Cracked

theorem past (w : Cracked P U Q x j b p) (hi : i < b) (r : Nat) :
    P.p i r = U.p i r := by
  rcases w.mid with ⟨_,rfl,_⟩|⟨_,_,d⟩
  · rfl
  exact d.past hi r

theorem lenB (w : Cracked P U Q x j b p) : b ≤ U.n := by
  rcases w.mid with ⟨rfl,rfl,_⟩|⟨_,_,d⟩
  · exact w.le
  exact d.ge

theorem hit (w : Cracked P U Q x j b p) : U.p b 1 = P.p x 1 := by
  rcases w.mid with ⟨rfl,rfl,_⟩|⟨_,_,d⟩
  · rfl
  exact d.toU

theorem width (w : Cracked P U Q x j b p) : Q.n+p = P.n+j+1 := by
  have := w.out.size
  have := w.firstCut.1
  rcases w.mid with ⟨rfl,rfl,rfl⟩|⟨_,_,d⟩
  · omega
  have := d.size;omega

theorem jump (w : Cracked P U Q x j b p) : Diff P Q (j+1) 1 := by
  have jb := w.firstCut.1
  have n := w.lenB
  have := w.edge
  have := w.le
  refine ⟨by omega,by omega,by have := w.out.size;omega,?_,?_,?_⟩
  · intro i hi r
    rw [w.past (by omega : i < b),common_initial w.out.common (by omega : i ≤ j)]
  · intro r hr;rw [show r=0 by omega,base,base]
  rw [w.out.first (by omega),Nat.sub_add_cancel (by omega : 1 ≤ b),w.hit]
  exact w.skip

theorem correct [R : Rank h] (w : Cracked P U Q x j b p) : Advance P Q := by
  have u : U.Marked ∧ P ≈ʳ U := by
    rcases w.mid with ⟨_,rfl,_⟩|⟨e,⟨_,z⟩,d⟩
    · exact ⟨w.mp,.refl _⟩
    exact ⟨d.mq,w.raisedRank e z d⟩
  have n := w.lenB
  obtain ⟨jb,bx,_⟩ := w.firstCut
  have prev : U.take (b-1) = P.take (b-1) :=
    take_same _ (by omega) (by have := w.le;omega)
      (fun _ hi r => (w.past (by omega) r).symm)
  refine ⟨w.out.shortMark u.1,w.jump.lex,u.2.trans
    (w.out.deleteRank u.1 (by rw [prev];exact w.before (by omega)) (by omega) ?_)⟩
  intro h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),w.hit,← w.past (by omega : j+1 < b)]
  exact w.skip

end Cracked
end BM.Table
