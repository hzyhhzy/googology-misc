import ParenEarly
/-!
Use the first block for the new anchor and the second block
for the whole common continuation up to its first reference.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {q g : Nat}

theorem Early.live (w : Early P Q a q g) (e : Q.n = q+g) : Q.Live := by
  by_cases hl : Q.Live
  · exact hl
  have b := inert_last hl (by omega : 0 < 1)
  rw [e,w.use] at b
  have := w.pos;omega

theorem Early.pair (w : Early P Q a q g) (slot : Hinge P Q a 1 a q)
    (e : Q.n = q+g) (top : Q.top = 1) :
    FixedCover P.drop (Q.expand 1) (a-1) := by
  have hq := w.live e
  have root : Q.root = a := by rw [hq.root_eq,top,e,w.use]
  have ga := w.gap
  have aq := slot.right
  have ap := w.pos
  have ps := slot.size
  have bound := hq.root_w
  have dn := drop_n P
  let f := fun i : Nat => if i < a then i else if i = a then q+1 else q+(i-a)+Q.w
  have before (i : Nat) (hi : i < a) : f i = i := if_pos hi
  have atA : f a = q+1 := by simp [f]
  have later (i : Nat) (hi : a < i) : f i = q+(i-a)+Q.w := by
    unfold f;rw [if_neg (by omega : ¬i < a),if_neg (by omega : i ≠ a)]
  refine ⟨f,⟨before _ ap,?_,?_,?_⟩,fun i hi => before _ (by omega)⟩
  · rw [hq.expand_n,Nat.one_mul,later _ (by omega)];omega
  · intro i j ij _
    unfold f;repeat' first | split | omega
  intro i hi r hr
  rw [drop_p (by omega : i < P.n)]
  rcases Nat.lt_trichotomy i a with lt|eq|gt
  · rw [before i lt,before _ (Nat.lt_of_le_of_lt (P.le _ _) lt),
      slot.fixed (.inl lt),←expand_old (by omega : i < Q.n) 1]
    exact .one _ _ _
  · subst i
    rw [atA,before _ (P.lt ap _)]
    rcases Nat.eq_or_lt_of_le hr with he|he
    · change 1 = r at he
      rw [←he,w.tip,←expand_old (by omega : q+1 < Q.n) 1]
      exact .one _ _ _
    rw [w.clear r he];exact .zero _ _ _
  let j := q+(i-a)
  have jl : q < j := by unfold j;omega
  have jh : j < Q.n := by unfold j;omega
  have copy : (Q.expand 1).p (j+Q.w) r = move a Q.w (Q.p j r) := by
    have eq := hq.expand_copy (by omega : Q.root < j) jh (Nat.le_refl 1) r
    rwa [root,Nat.one_mul] at eq
  have rel : Link a 1 a q r (P.p i r) (Q.p j r) := by
    have rel := slot.tail (by omega : 0 < i-a) (by omega) r hr
    rw [Nat.add_sub_of_le (Nat.le_of_lt gt)] at rel;exact rel
  rw [later _ gt]
  change Chain _ _ (j+Q.w) _
  apply Chain.step
  rw [copy]
  rcases rel with ⟨eq,hx⟩|⟨u,hu,lo,up⟩
  · have lt : P.p i r < a := by
      by_cases hk : P.p i r = a
      · have l := hx.limit (by omega) hk
        have z := w.free j jl (by omega)
        rw [show r=1 by omega] at eq hk
        omega
      have := hx.le;omega
    rw [before _ lt,←eq,move_lt lt]
    exact .refl _
  rw [lo,up,move_ge (by omega : a ≤ q+u),later _ (by omega)]
  rw [Nat.add_sub_cancel_left];exact .refl _

theorem Early.single [R : Rank h] (w : Early P Q a q g) (slot : Hinge P Q a 1 a q)
    (e : Q.n = q+g) (top : Q.top = 1) (mq : Q.Marked) : P ≼ʳ Q := by
  have hq := w.live e
  have ht := w.gap
  have hp := slot.live (by omega) hq
  have tp := (slot.top (by omega)).trans top
  have := w.pos
  obtain ⟨p,q⟩ := slot.use e w
  have cp : P.root = a-1+1 := by rw [hp.root_eq,tp,p];omega
  have cq : Q.root = a-1+1 := by rw [hq.root_eq,top,q];omega
  apply Weak.of_terms
  intro k _
  obtain ⟨j,f,u,_⟩ := (w.pair slot e top).copies hp hq tp top cp cq k
  exact (u.rank (mq.expand _)).thenBelow (expand_below hq.npos j)

end BM.Table
