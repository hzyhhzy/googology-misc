import ParenContextChoice
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Only the anchor can change in the prefix of a detached tail.
The old address must still reach its replacement along every used row. -/
theorem Detached.redirect (w : Detached X u m u) (up : 0<u)
    (v : Emb X Q g) (p : Emb (X.take u) Q f)
    (old : ∀ x, x<u → g x=f x) (way : Chain Q m (g u) (f u)) (mq : Q.Marked) :
    Emb X Q (fun i => if i≤u then f i else g i) := by
  have hu := w.le
  have len : (X.take u).n=u := Nat.min_eq_left hu
  refine ⟨by rw [if_pos (Nat.zero_le _),p.zero],?_,?_,?_⟩
  · split
    · exact p.size (by omega)
    exact v.bound
  · intro i j l hj
    by_cases a : j≤u
    · rw [if_pos a,if_pos (by omega : i≤u)];exact p.mono l (by omega)
    rw [if_neg a]
    split
    · exact Nat.lt_of_le_of_lt (Nat.le_trans (p.weak (by assumption) (Nat.le_of_eq len.symm)) way.le)
        (v.mono (by omega) hj)
    exact v.mono l hj
  intro i hi r hr
  by_cases a : i≤u
  · rw [if_pos a,if_pos (Nat.le_trans (X.le i r) a),←X.take_p a]
    exact p.edge (by omega) _ hr
  rw [if_neg a]
  have b := v.edge hi r hr
  split
  · rename_i hu'
    rcases w.safe (by omega) hi hr hu' with h|⟨h,l⟩
    · rw [←old _ h];exact b
    rw [h] at b ⊢
    exact b.trans (mq.mono (v.size hu) way (by omega))
  exact b

theorem Detached.shorten (w : Detached X u m i) :
    Slot X (X.stitch (X.take u) i) u m i u := by
  have e := w.relax.delete
  refine ⟨e.left,e.right,e.le,e.ge,e.len,fun h => common_initial e.common h.le _,?_⟩
  intro z hz hv r hr
  rcases e.tail hz hv r hr with ⟨h,s⟩|b
  · rw [←h];exact .fixed (w.safe (by omega) (by have := e.size;omega) hr (Nat.le_trans s.le w.base))
  exact .inr b

/-- Recover an embedded occurrence after a fixed prefix. -/
theorem Detached.restore (w : Detached X u m u) (up : 0<u)
    (v : Emb X Q g) (p : Emb (X.take u) B f) (bg : Pre B Q)
    (old : ∀ x, x<u → g x=f x) (way : Chain Q m (g u) (f u)) (mq : Q.Marked)
    (sep : u<X.n → B.n<g (u+1)) :
    ∃ F, Emb (B.join X u f) Q F := by
  have l := p.join w.le
  refine ⟨_,l.restore (by rw [join_take];exact bg) (w.redirect up v (p.extend bg) old way mq) ?_ ?_⟩
  · intro x hx
    rw [retarget_old hx,if_pos hx]
  intro h
  rw [if_neg (by omega : ¬u+1≤u)];exact sep h

end BM.Table
