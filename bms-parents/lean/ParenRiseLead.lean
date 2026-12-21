import ParenBloom
/-!
An increase at the last column cannot first break a lead
comparison. That would exhibit an earlier eligible column.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Crown.underCap (c : Crown P x m t) (hi : i ≤ x) (hr : r<m) :
    (P.capAt x m t).p i r=P.p i r := by
  rcases Nat.eq_or_lt_of_le hi with e|l
  · rw [e];exact c.beforeRow hr
  exact c.prior l _

theorem Crown.share (c : Crown P x m t) (hi : i≤x) (hr : r<m) :
    Chain (P.capAt x m t) r i y ↔ Chain P r i y :=
  ⟨fun p => p.same fun _ _ h => (c.underCap (Nat.le_trans h hi) hr).symm,
   fun p => p.same fun _ _ h => c.underCap (Nat.le_trans h hi) hr⟩

theorem Rise.stay (w : Rise P n t m x) (h : Inspect n t m r i x)
    (_p : Chain P (m-1) i t) (lt : t<i) : n≤i := by
  unfold Inspect at h;have := w.lo;omega

theorem Launch.lead (w : Launch P n t m x) (h : Inspect n t m r i x)
    (p : (P.capAt x m t).Pair r i x) :
    (P.capAt x m t).InOrder r i x := by
  have c := w.crown
  have hi := p.lt
  constructor
  · intro s hs prev
    by_cases high : m<s
    · rw [c.above high];omega
    by_cases same : r+1=s
    · rw [←same,p.eq];exact Nat.le_refl _
    have g : P.InOrder r i x := by
      apply w.order w.lo h
      refine ⟨p.row,p.pos,hi,w.up,(c.share (Nat.le_refl _) (by omega : r<m)).mp p.path,?_⟩
      have e := p.eq
      rwa [c.prior hi,c.beforeRow (by omega : r+1<m)] at e
    have old : ∀ j, r<j → j<s → P.p x j=P.p i j := by
      intro j hj hj'
      have e := prev j hj hj'
      rwa [c.prior hi,c.beforeRow (by omega : j<m)] at e
    rw [c.prior hi]
    rcases Nat.eq_or_lt_of_le (by omega : s ≤ m) with eq|l
    · subst s
      rw [c.hit]
      apply Nat.le_of_not_gt
      intro small
      have e := old (m-1) (by omega) (by omega)
      have y := w.path.next (Nat.ne_of_gt w.lt)
      rw [e] at y
      have it := Nat.lt_of_le_of_lt y.le (P.lt p.pos _)
      apply w.reject (w.stay h (.step y) it) hi (.step y) small
      intro j hj e'
      apply g.lead j (by omega)
      intro l hl hl'
      rcases Nat.lt_or_ge l m with l|l
      · exact old _ hl l
      exact e' _ (by omega) hl'
    rw [c.beforeRow l]
    exact g.lead _ hs old
  intro _ j hj hj'
  rw [c.n] at hj';omega

theorem Match.follow (mt : P.Match a b d) (ha : a<b)
    (p : Chain P r (b+d) t) (hr : 0<r) (hd : 0<d)
    (edge : P.p (b+d) r=move a (b-a) (P.p (a+d) r)) (hb : t<b) :
    (Chain P r (b+d) b ∧ Chain P r (a+d) a) ∨
      (t<a ∧ Chain P r (a+d) t) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have e := p.next (by omega)
    rw [edge] at e
    rcases Nat.lt_or_ge (P.p (a+d) r) a with l|g
    · rw [move_lt l] at e
      exact .inr ⟨Nat.lt_of_le_of_lt e.le l,.step e⟩
    rw [move_ge g] at e
    obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le g
    have f : P.p (b+d) r=b+i := by rw [edge,move_ge g];omega
    rw [show P.p (a+d) r+(b-a)=b+i by omega] at e
    by_cases eq0 : i=0
    · subst i;rw [Nat.add_zero] at eq f
      exact .inl ⟨.step (by rw [f];exact .refl _),.step (by rw [eq];exact .refl _)⟩
    have hi : i<d := by have := P.lt (by omega : 0<a+d) r;omega
    have low : 0<i := by omega
    rcases ih i hi (fun j hj hj' => mt _ hj (by omega)) e low (mt i low hi r hr)
      with ⟨x,y⟩|⟨l,y⟩
    · exact .inl ⟨.step (by rw [f];exact x),.step (by rw [eq];exact y)⟩
    exact .inr ⟨l,.step (by rw [eq];exact y)⟩

end BM.Table
