import ParenFixedSlot
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


def DirectUse (X : Table h) (u r p : Nat) :=
  ∃ x, p<x ∧ x≤X.n ∧ X.p x r=u

theorem Hinge.limitTo (e : Hinge X Y i m p q) (ui : u<i) (d : Detached X u r p) :
    Slot X Y u r p q := by
  refine ⟨d.base,Nat.le_trans (Nat.le_of_lt ui) e.right,e.le,e.ge,e.len,
    fun h => e.past (Nat.lt_of_le_of_lt h.le ui) _,?_⟩
  intro a ha hv s hs
  rcases e.tail ha hv s hs with ⟨l,z⟩|h
  · exact .inl ⟨l,d.safe (by omega) (by have := e.size;omega) hs (Nat.le_trans z.le e.left)⟩
  exact .inr h

theorem DirectUse.through (w : DirectUse X u r p) (e : Slot X Y u r p q) (hr : 0<r) :
    DirectUse Y u r q := by
  obtain ⟨x,a,b,c⟩ := w
  obtain ⟨y,d,l,h⟩ := e.hinge.present a b hr (by rw [c];exact e.left)
  exact ⟨y,d,l,h.trans c⟩

theorem highestUse (nu : ¬Capped X u m p) (pos : 0<u) :
    ∃ r, m<r ∧ r≤h ∧ DirectUse X u r p ∧ Capped X u r p := by
  have v : ∃ n, ∃ r, m<r ∧ n=h-r ∧ DirectUse X u r p := by
    apply Classical.byContradiction;intro a
    exact nu (fun {x r} l k z y => a ⟨h-r,r,z,rfl,x,l,k,y⟩)
  obtain ⟨_,⟨r,l,rfl,w⟩,q⟩ := firstWitness v
  have b : r≤h := by
    apply Nat.le_of_not_gt;intro g
    obtain ⟨x,_,_,e⟩ := w;rw [X.above g] at e;omega
  refine ⟨r,l,b,w,?_⟩
  intro x j a d s k
  have h0 : j≤h := by
    apply Nat.le_of_not_gt;intro g;rw [X.above g] at k;omega
  exact q (h-j) (by omega) ⟨j,by omega,rfl,x,a,d,k⟩

variable [R : Rank h]

theorem DirectUse.insert (w : DirectUse X u r A.n) (d : Detached X u r A.n)
    (mx : X.Marked) (e : Pre A X) (c : CopyAt A u r) :
    ∃ Y, Pre (A.fullCopy u r 1) Y ∧ Slot X Y u r A.n (A.fullCopy u r 1).n ∧
      Y.Marked ∧ Y ≼ʳ X := by
  obtain ⟨x,a,b,y⟩ := w
  obtain ⟨n,p,k⟩ := d.wall.receipt mx c.pos c.row ⟨x,r,a,b,Nat.le_refl _,y⟩
  have sl := e.insertSlot (c.pre (k:=1))
  have pr := X.stitch_pre (A.fullCopy u r 1) A.n
  exact ⟨_,pr,(sl.narrow d).flip,sl.marked mx (by rw [pr.take_eq];exact c.mark),
    (p.insert e c mx k).1⟩

end BM.Table
