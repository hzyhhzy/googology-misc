import ParenRecall
/-!
The original anchor can never be cut by an unfinished
return. Otherwise the final column would be copied from the
frozen prefix and its m-parent would lie on the wrong side.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

namespace Recall

theorem middleCut (w : Recall P G n t m) (l : G.n<P.n) (out : G.root<n) :
    Chain P (m-1) P.n G.n ∧ m-1 < G.top := by
  have lt := w.log.fair.root_le w.live out
  have z := w.live
  have := w.priorT
  have d := z.lt
  obtain ⟨j,b,hj,hb,hb',eq⟩ := z.block (by omega : G.root ≤ P.n) w.log.pre.le
  have one : j=1 := by
    by_cases lo : 1+1 ≤ j
    · have g := Nat.mul_le_mul_right G.w lo
      rw [Nat.succ_mul,Nat.one_mul] at g
      have := w.width
      have := w.startG
      have := z.root_w;omega
    by_cases e : j=0
    · rw [e,Nat.zero_mul,Nat.add_zero] at eq;omega
    omega
  subst j
  have f := w.path.pre w.log.pre (Nat.le_refl _)
  conv at f => arg 3;rw [eq]
  have ge : G.root+1*G.w=G.n := by rw [Nat.one_mul,z.root_w]
  obtain ⟨a,_,g⟩ := z.via_head hj lt (by omega) hb hb' f
  rw [←eq,ge] at a
  exact ⟨a.cut w.log.pre (Nat.le_refl _),g⟩

theorem innerCut (w : Recall P G n t m) (l : G.n<P.n) : n ≤ G.root := by
  apply Nat.le_of_not_gt;intro out
  have z := w.live
  have lt := w.log.fair.root_le z out
  obtain ⟨p,g⟩ := w.middleCut l out
  have h := w.middle l p w.priorT
  have big := (h.next (Nat.ne_of_gt w.priorT)).le
  have high : m<G.top := by
    apply Nat.lt_of_not_ge
    intro le
    rw [w.seam le] at big
    have := P.lt z.pos m;omega
  have small : G.root<t := by
    have s := w.log.fair.root z out;unfold Safe at s;have := z.pos;omega
  have c : Chain P m G.n G.root := by
    apply Chain.step
    rw [w.log.diff.rows m high]
    exact (z.root_chain w.log.fair.mp (Nat.le_of_lt high)).same
      fun _ _ hi => w.old (Nat.lt_of_le_of_lt hi (G.lt z.npos m)) _
  have hi := ((c.squeeze h lt).next (Nat.ne_of_gt small)).le
  have e := w.cell
  rw [w.log.pre.eq (Nat.le_refl _)] at e
  have e1 := P.lt w.pos m
  have e2 := w.priorT
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have u := z.period_first (by omega : 0<q) (by rw [←eq];exact w.log.pre.le :
    G.n+q ≤ (G.expand P.n).n) m
  rw [←eq,e] at u
  have := z.root_w
  unfold move at u;split at u <;> omega

theorem end_or_inside (w : Recall P G n t m) :
    P.capAt P.n m t=G ∨ n≤G.root := by
  rcases Nat.eq_or_lt_of_le w.len with eq|lt
  · rcases Nat.eq_or_lt_of_le (w.floor eq) with h|h
    · exact .inl (w.equal eq h)
    exact .inr (w.early eq h)
  exact .inr (w.innerCut lt)

end Recall
end BM.Table
