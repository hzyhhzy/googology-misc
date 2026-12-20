import BMTwinLower
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace Split

theorem twig (w : Split P Q a s x) : Twig (Q.take (x+1)) a := by
  have c := w.twin
  have h := w.lt
  have n : (P.take x).n = x := Nat.min_eq_left w.le
  have m : (Q.take (x+1)).n = x+1 := by rw [c.len,n]
  have p : Chain (P.take x) 1 (P.take x).n a := by
    rw [n];exact w.path.cut (P.take_pre _) (Nat.le_of_eq n.symm)
  have z := p.next (Nat.ne_of_gt c.lt)
  have old := c.prior_path ((P.take x).lt (Nat.lt_trans w.pos c.lt) 1) z
  rw [move_self] at old
  refine ⟨by omega,.step ?_⟩
  rw [c.last 1 (by omega),if_neg]
  · exact old
  rintro ⟨eq,e⟩
  obtain ⟨d,b,f⟩ := w.data
  have g : Away (P.take x) a s d b := ⟨f,Nat.le_of_eq e.1,fun _ => e.2⟩
  exact Nat.ne_of_lt g.highCut eq

theorem enters (w : Split P Q a s x) (ha : a+1 ≤ i) (hi : i ≤ x+1) :
    Chain Q 1 i (a+1) := by
  have e := w.twig
  have h : (Q.take (x+1)).n = x+1 := Nat.min_eq_left (by rw [w.len];have := w.le;omega)
  have p := e.path.pre (Q.take_pre _) (Nat.le_refl _)
  rw [h] at p
  exact w.ordinary.forest (by rw [w.len];have := w.le;omega) p ha hi

theorem branch (w : Split P Q a s x) (ha : a < i) (hi : i ≤ x) :
    Twig (Q.take (i+1)) a := by
  have e : (Q.take (i+1)).n = i+1 := Nat.min_eq_left (by rw [w.len];have := w.le;omega)
  refine ⟨by omega,?_⟩
  rw [e]
  exact (w.enters (by omega) (by omega : i+1 ≤ x+1)).cut (Q.take_pre _) (Nat.le_of_eq e.symm)

theorem early (w : Split P Q a s x) (ha : a < i) (hi : i < x) :
    Clone (P.take i) (Q.take (i+1)) a s := by
  have h := w.le
  refine ⟨w.pos,by rw [take_n];omega,by rw [take_n,take_n,w.len];omega,?_,?_,?_⟩
  · intro j hj r
    rw [Q.take_p (by omega : j ≤ i+1),P.take_p (by omega : j ≤ i),w.old hj]
  · intro r hr
    rw [Q.take_p (by omega : a+1 ≤ i+1),P.take_p (Nat.le_of_lt ha),w.tip _ hr]
  intro j hj hu r hr
  rw [take_n] at hu
  rw [Q.take_p (by omega : j+1 ≤ i+1),P.take_p (by omega : j ≤ i),w.inner hj (by omega) hr]

end Split

theorem Twig.lower (w : Twig P a) (ht : 1 < P.top) : Twig P.lower a := by
  have l : P.Live := Nat.lt_trans (Nat.succ_pos 0) ht
  have h := w.pos
  refine ⟨by rw [l.lower_n];omega,?_⟩
  rw [l.lower_n]
  exact w.path.same fun i _ hi => by
    rcases Nat.eq_or_lt_of_le hi with eq|lt
    · rw [eq,l.lower_last,seam,if_pos ht]
    exact lower_old lt _

end BM.Table
