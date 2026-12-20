import BMHeadSupply
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Slide.with_taller (b : Slide G Q G.root d (G.top+1)) (l : G.Live)
    (mq : Q.Marked) (pos : 0 < d) (tip : Q.p (G.root+d) G.top = G.root)
    (lo : ∀ r, 0 < r → r ≤ G.top → Q.p (G.root+d) r = G.root) :
    let J := Q.weaken G.top G.root
    J.Marked ∧ Emb J Q id ∧ J.root = G.root ∧ HatCover G J d (move G.root d) := by
  let J := Q.weaken G.top G.root
  have n := b.len
  have bp := l.pos
  have bl := l.lt
  have w : G.root+d < Q.n := by omega
  have lt : G.root < Q.n := by omega
  have hi := G.top_le
  have act : Chain Q G.top Q.n G.root := by
    apply Chain.step
    rw [←b.top l.lt,←(b.live l l.lt).root_eq,b.root l l.lt,move_self,b.top l.lt]
    exact .step (by rw [tip];exact .refl _)
  have mk := mq.weaken lt l hi act
  have f := weaken_emb lt l hi act
  have root := weaken_root lt bp l hi
  have ht : J.top = G.top := weaken_top lt bp l hi
  have h : J.Live := by unfold Live;rw [ht];exact l
  have j : J.n = Q.n := rfl
  have past : Common J Q := Q.weaken_common _ _
  have base : ∀ i, i ≤ G.root → ∀ r, r ≤ G.top → J.p i r = G.p i r := by
    intro i h r hr
    rw [past.past (by omega : i < J.n),b.old (by omega : i < G.root ∨ i=G.root ∧ r < G.top+1)]
  refine ⟨mk,f,root,⟨l,h,mk,ht,by rw [move_ge (Nat.le_of_lt bl),j,n],move_lt bp _,
    fun _ _ hij _ => move_mono hij,by rw [root,move_self],?_,?_,?_,?_,?_⟩⟩
  · intro i hi;rw [move_lt hi,root];exact hi
  · intro i hi r hr high
    have c := b.emb.hit hi r
    rcases Nat.eq_or_lt_of_le hi with eq|lt
    · subst i
      rw [move_ge (Nat.le_of_lt bl),←n]
      apply Chain.step
      rw [show J.p Q.n r = Q.p Q.n r from Q.weaken_low _ (high rfl)]
      have q := b.emb.next (Nat.le_refl _) r
      rw [move_ge (Nat.le_of_lt bl),←n] at q
      exact past.flip.path (Q.lt (by omega) _) q
    exact past.flip.path (by rw [n];have := move_high G.root d i;omega) c
  · intro r hr hs
    rw [root,move_lt (G.lt bp _),←base G.root (Nat.le_refl _) r hs]
    exact .one _ _ _
  · intro r hr hs
    rw [root,past.past (by omega : G.root+d < J.n),lo r hr hs]
  intro r hr
  rw [root,past.past (by omega : G.root+d < J.n),b.high hr,move_lt (G.lt bp _)]

theorem HeadSupply.lower_hat [R : Rank h] (w : HeadSupply P G) (hj : 0 < j) :
    ∃ J, J.root = G.root ∧ Pre (P.expand j) J ∧ J ≺ʳ P ∧
      HatCover G J (j*P.w) (move G.root (j*P.w)) := by
  obtain ⟨K,b,old,mk,lt⟩ := w.hat hj
  obtain ⟨early,tip,lo⟩ := w.entry hj b old
  obtain ⟨_,f,r,c⟩ := b.with_taller w.live mk (Nat.mul_pos hj w.pos.wpos) tip lo
  refine ⟨_,r,?_,(f.rank mk).thenBelow lt,c⟩
  have l := w.live.lt
  have n : (P.expand j).n < K.n := by rw [w.pos.expand_n,w.len,b.len];omega
  refine ⟨Nat.le_of_lt n,?_⟩
  intro i hi r
  rw [(K.weaken_common _ _).past (Nat.lt_of_le_of_lt hi n),early.eq hi]

end BM.Table
