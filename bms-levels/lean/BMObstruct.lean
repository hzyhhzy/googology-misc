import BMGap
/-!
A first excess after a matching T is forbidden by a pair of consecutive
heads. When the seam is a sibling, an edge past its common parent must
already stay inside the previous tree.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s : Nat} {P Q : Table h}

theorem Ordinary.over (o : P.Ordinary) (hx : x ≤ P.n) (hb : b < x)
    (gt : P.p b 1 < P.p x 1) : b ≤ P.p x 1 := by
  by_cases e : P.p x 1 < b
  · exact False.elim (Nat.not_le_of_lt gt
      (o.inside hx (.one _ _ _) e (Nat.le_of_lt hb)))
  omega

theorem Diff.obstruct_pair (e : Diff P Q (b+t) s) (ok : Q.Pair r a b → Q.InOrder r a b)
    (p : P.Pair r a b) (tie : P.Tie r a b) (ht : 0 < t)
    (st : Stream Q b t)
    (rep : ∀ u, 0 < u → u ≤ t → ∀ j, 0 < j →
      P.p (b+u) j = move a (b-a) (P.p (a+u) j)) : False := by
  have hab := p.lt
  have col := e.cols
  have cq : Q.Pair r a b := by
    refine ⟨p.row,p.pos,hab,by have := e.right; omega,?_,?_⟩
    · exact p.path.same (fun j _ hu => (col j (by omega) _).symm)
    rw [← col a (by omega),← col b (by omega),p.eq]
  have tq : Q.Tie r a b := by
    intro j hj
    rw [← col a (by omega),← col b (by omega),tie j hj]
  have v := (ok cq).next tq
  have mt : Q.Match a b t := by
    intro u hu hu' j hj
    rw [← col _ (by omega : b+u < b+t),← col _ (by omega : a+u < b+t),rep u hu (by omega) j hj]
  have z := v t ht e.right st mt s e.rpos (by
    intro j hj hj'
    rw [← e.rows _ hj',← col _ (by omega : a+t < b+t),rep t ht (Nat.le_refl _) _ hj])
  rw [← col _ (by omega : a+t < b+t),← rep t ht (Nat.le_refl _) s e.rpos] at z
  exact Nat.not_le_of_lt e.lt z

theorem Diff.obstruct (e : Diff P Q (b+t) s) (g : Q.Ordered i)
    (hi : i ≤ a) (p : P.Pair r a b) (tie : P.Tie r a b) (ht : 0 < t)
    (st : Stream Q b t)
    (rep : ∀ u, 0 < u → u ≤ t → ∀ j, 0 < j →
      P.p (b+u) j = move a (b-a) (P.p (a+u) j)) : False :=
  e.obstruct_pair (g hi) p tie ht st rep

theorem Diff.sibling_pair (e : Diff P Q x s) (g : Q.Ordinary)
    (ok : Q.Pair 0 b x → Q.InOrder 0 b x) (hb : 0 < b) (hx : b < x)
    (eq : ∀ r, 0 < r → P.p x r = P.p b r) : b ≤ Q.p x 1 := by
  have h1 := e.rpos
  have f := e.lt
  rw [eq s h1,e.cols _ hx] at f
  by_cases h : s = 1
  · subst s
    exact g.over e.right hx f
  have q : Q.Pair 0 b x := by
    refine ⟨by have := e.rle; omega,hb,hx,e.right,.base _ (by omega),?_⟩
    rw [← e.cols b hx,← e.rows (0+1) (by omega),eq _ (by omega)]
  have u := (ok q).lead s h1 (by
    intro j hj hj'
    rw [← e.cols b hx,← e.rows _ hj',eq _ hj])
  omega

theorem Diff.sibling (e : Diff P Q x s) (g : Q.Good) (hb : 0 < b) (hx : b < x)
    (eq : ∀ r, 0 < r → P.p x r = P.p b r) : b ≤ Q.p x 1 :=
  e.sibling_pair g.ordinary (g.order (Nat.zero_le _)) hb hx eq

theorem Live.noExtension_pair (hl : P.Live) (o : P.Ordinary) (g : Q.Ordinary)
    (ok : ∀ ⦃a b⦄, (a=P.root ∨ P.n ≤ a) → P.n ≤ b → Q.Pair (P.top-1) a b → Q.InOrder (P.top-1) a b)
    (sib : Q.Ordered P.n)
    (e : Diff (P.expand k) Q (P.root+(i+1)*P.w+t) s)
    (hi : i+1 ≤ k) (ht : 0 < t) (hw : t ≤ P.w) : False := by
  have hm : 0 < P.top := hl
  have ht' : P.top-1 < P.top := by omega
  have a := hl.pos
  have ab := hl.block_lt hl.lt (Nat.le_refl _) (show i < i+1 by omega)
  have left := hl.bound_copy hl.lt hi
  have tie : (P.expand k).Tie (P.top-1) (P.root+i*P.w) (P.root+(i+1)*P.w) := by
    intro j hj
    rw [hl.expand_head hi (by omega : P.top ≤ j),
      hl.expand_head (by omega : i ≤ k) (by omega : P.top ≤ j)]
  have p : (P.expand k).Pair (P.top-1) (P.root+i*P.w) (P.root+(i+1)*P.w) := by
    refine ⟨by have := P.top_le; omega, by omega,ab,left,
      hl.head_path o.marked ht' (by omega) hi,?_⟩
    exact (tie _ (by omega)).symm
  have bound : P.root+i*P.w=P.root ∨ P.n ≤ P.root+i*P.w := by
    cases i
    · simp
    rw [Nat.succ_mul];have := hl.root_w;omega
  apply e.obstruct_pair (ok bound (by rw [hl.head_succ];omega : P.n ≤ P.root+(i+1)*P.w)) p tie ht
  · intro u hu hu'
    have hu0 := hl.root_w
    rcases Nat.eq_or_lt_of_le hu' with h|h
    · subst u
      suffices d : P.root+(i+1)*P.w ≤ (P.expand k).p (P.root+(i+1)*P.w+t) 1 ∨
          (∀ r, 0 < r → (P.expand k).p (P.root+(i+1)*P.w+t) r =
            (P.expand k).p (P.root+(i+1)*P.w) r) by
        rcases d with le|eq
        · rcases Nat.eq_or_lt_of_le e.rpos with hr|hr
          · have l := e.lt
            rw [← hr] at l
            exact Nat.le_trans le (Nat.le_of_lt l)
          rw [← e.rows _ hr]
          exact le
        exact e.sibling_pair g (sib (by rw [Nat.succ_mul];omega : P.n ≤ P.root+(i+1)*P.w))
          (by omega) (by omega) eq
      rcases Nat.eq_or_lt_of_le hw with hwt|hwt
      · subst t
        have ee : P.root+(i+1)*P.w+P.w = P.root+(i+1+1)*P.w := by
          rw [Nat.succ_mul (i+1),Nat.add_assoc]
        have hk := hl.index_le_k (Nat.le_refl _) (by rw [← ee]; exact e.left :
          P.root+(i+1+1)*P.w ≤ (P.expand k).n)
        rw [ee]
        rcases Nat.eq_or_lt_of_le hm with he|he
        · right
          intro j hj
          rw [hl.expand_head hk (by omega : P.top ≤ j),hl.expand_head hi (by omega : P.top ≤ j)]
        exact .inl (hl.head_low o.marked hk he)
      exact .inl (hl.in_block o.marked hi (by omega) ht o)
    rw [← e.cols _ (by omega : P.root+(i+1)*P.w+u < P.root+(i+1)*P.w+t)]
    exact hl.in_block o.marked hi (by omega) hu o
  intro u hu hu' j _
  exact hl.period (by omega) hu (by have := e.left; omega) _

theorem Live.noExtension (hl : P.Live) (o : P.Ordinary) (g : Q.Good)
    (e : Diff (P.expand k) Q (P.root+(i+1)*P.w+t) s)
    (hi : i+1 ≤ k) (ht : 0 < t) (hw : t ≤ P.w) : False :=
  hl.noExtension_pair o g.ordinary (fun _ _ _ _ => g.order (Nat.zero_le _))
    (fun _ _ _ _ => g.order (Nat.zero_le _)) e hi ht hw

theorem Live.noLater_pair (hl : P.Live) (o : P.Ordinary) (g : Q.Ordinary)
    (ok : ∀ ⦃a b⦄, (a=P.root ∨ P.n ≤ a) → P.n ≤ b → Q.Pair (P.top-1) a b → Q.InOrder (P.top-1) a b)
    (sib : Q.Ordered P.n)
    (e : Diff (P.expand k) Q x s) (hx : P.n < x) : False := by
  have := hl.lt
  obtain ⟨i,b,hi,hb,hb',he⟩ := hl.block (by omega : P.root ≤ x-1)
    (by have := e.left; omega : x-1 ≤ (P.expand k).n)
  obtain _|i := i
  · simp only [Nat.zero_mul,Nat.add_zero] at he
    omega
  let t := b+1-P.root
  have ee : x = P.root+(i+1)*P.w+t := by unfold t; omega
  rw [ee] at e
  exact hl.noExtension_pair o g ok sib e hi (by unfold t; omega) (by unfold t; have := hl.root_w; omega)

theorem Live.noLater (hl : P.Live) (o : P.Ordinary) (g : Q.Good)
    (e : Diff (P.expand k) Q x s) (hx : P.n < x) : False :=
  hl.noLater_pair o g.ordinary (fun _ _ _ _ => g.order (Nat.zero_le _))
    (fun _ _ _ _ => g.order (Nat.zero_le _)) e hx

end BM.Table
