import BMHatCover
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace HatCover

theorem gain (w : HatCover P Q d f) : 0 < d := by
  have l := w.low (by omega : 0 < 1) w.left
  have h := Q.lt (by have := w.right.pos;omega : 0 < Q.root+d) 1
  rw [l] at h
  omega

theorem low_copy (w : HatCover P Q d f) (hr : 0 < r) (hs : r ≤ P.top) :
    Q.turn.p (Q.n+d) r = Q.n := by
  have h := w.right.root_w
  rw [show Q.n+d = Q.root+d+Q.w by omega,
    w.right.turn_copy (by have := w.gain;omega : Q.root < Q.root+d) (Nat.le_of_lt w.bound),
    w.low hr hs,move_self,h]

theorem high_copy (w : HatCover P Q d f) (hr : P.top < r) :
    Q.turn.p (Q.n+d) r = f (P.p P.root r) := by
  have h := w.right.root_w
  rw [show Q.n+d = Q.root+d+Q.w by omega,
    w.right.turn_copy (by have := w.gain;omega : Q.root < Q.root+d) (Nat.le_of_lt w.bound),
    w.high hr,move_lt (w.early (P.lt w.left.pos _))]

theorem anchor (w : HatCover P Q d f) (hr : 0 < r) (hs : r ≤ P.top) :
    Chain Q.turn r Q.n (Emb.extendTurn P Q f (P.turn.p P.n r)) := by
  apply Chain.step
  rw [w.left.turn_seam,w.right.turn_seam,seam,seam,w.top]
  rcases Nat.eq_or_lt_of_le hs with eq|lt
  · rw [if_neg (Nat.not_lt.mpr (Nat.le_of_eq eq.symm)),if_neg (Nat.not_lt.mpr (Nat.le_of_eq eq.symm)),
      w.old (Nat.le_of_lt (P.lt w.left.pos _))]
    exact ((w.real hr hs).next (Nat.ne_of_gt (w.early (P.lt w.left.pos _)))).turn_old
      (Nat.lt_trans (Q.lt w.right.pos _) w.right.lt)
  rw [if_pos lt,if_pos lt,Emb.extendTurn,if_pos (P.lt w.left.npos _)]
  have c := w.edge (Nat.le_refl _) hr (fun _ => lt)
  rw [w.last] at c
  exact (c.next (Nat.ne_of_gt (w.size (P.lt w.left.npos _)))).turn_old (Q.lt w.right.npos _)

theorem turn (w : HatCover P Q d f) : HatCover P.turn Q.turn d (Emb.extendTurn P Q f) := by
  have hp := w.left
  have hq := w.right
  refine ⟨hp.turn,hq.turn,w.mark.turn hq,by rw [hp.turn_top,hq.turn_top,w.top],w.forward,
    by rw [w.old (Nat.zero_le _),w.zero],fun _ _ hi hu => w.monotone hi hu,
    by rw [hp.turn_root,hq.turn_root,w.middle],?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hp.turn_root] at hi
    rw [hq.turn_root,Emb.extendTurn,if_pos hi]
    exact w.size hi
  · intro i hi r hr low
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i P.n with lt|eq|gt
    · rw [turn_old lt,Emb.extendTurn,if_pos lt,Emb.extendTurn,
        if_pos (Nat.lt_of_le_of_lt (P.le _ _) lt)]
      exact (w.edge (Nat.le_of_lt lt) hr (by omega)).turn_old (w.size lt)
    · subst i
      rw [w.middle]
      apply Chain.step
      rcases Nat.lt_or_ge P.top r with hi|lo
      · rw [w.high_copy hi,hp.turn_seam,seam,if_neg (Nat.not_lt.mpr (Nat.le_of_lt hi)),
          w.old (Nat.le_of_lt (P.lt hp.pos _))]
        exact .refl _
      rw [w.low_copy hr lo];exact w.anchor hr lo
    have hw := hp.root_w
    let j := i-P.w
    have hj : P.root < j := by unfold j;omega
    have hj' : j ≤ P.n := by unfold j;omega
    rw [show i=j+P.w by unfold j;omega,hp.turn_copy hj hj',
      ←move_ge (Nat.le_of_lt hj) P.w,w.carry hj',w.carry (Nat.le_trans (P.le _ _) hj')]
    have h : j = P.n → r < P.top := by
      intro e
      rw [←hp.turn_top]
      exact low (by rw [turn_n];unfold j at e;omega)
    exact (w.edge hj' hr h).turn_move
      (by rcases Nat.eq_or_lt_of_le hj' with eq|lt
          · rw [eq,w.last];omega
          exact Nat.le_of_lt (w.size lt)) w.mark hq
  · intro r hr hu
    rw [hp.turn_top] at hu
    rw [hp.turn_root,hq.turn_root];exact w.anchor hr hu
  · intro r hr hu
    rw [hp.turn_top] at hu
    rw [hq.turn_root];exact w.low_copy hr hu
  intro r hr
  rw [hp.turn_top] at hr
  rw [hp.turn_root,hq.turn_root,w.high_copy hr,hp.turn_seam,seam,
    if_neg (Nat.not_lt.mpr (Nat.le_of_lt hr)),w.old (Nat.le_of_lt (P.lt hp.pos _))]

theorem pump (w : HatCover P Q d f) (k : Nat) :
    ∃ g, HatCover (P.pump k) (Q.pump k) d g ∧ ∀ i, i < P.root → g i = f i := by
  induction k with
  | zero => exact ⟨_,w,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨g,t,old⟩ := ih
    refine ⟨_,t.turn,?_⟩
    intro i hi
    rw [t.old (by rw [w.left.pump_root];omega : i ≤ (P.pump k).root),old _ hi]

end HatCover
end BM.Table
