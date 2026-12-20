import BMPulse
/-!
Projection when the last controlling edge was left outside the moved
interval. The image of the short cut can be later than the long cut.
The two only need to rejoin in the rows below the controller.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b p q v x y t r s u d m : Nat} {P Q U V : Table h}
  {f g : Nat → Nat}

structure Rejoin (P Q : Table h) (f : Nat → Nat) : Prop where
  lp : P.Live
  lq : Q.Live
  top : P.top = Q.top
  before : Emb P.drop Q.drop f
  last : f P.n = Q.n
  left : ∀ {i}, i < P.root → f i < Q.root
  right : Q.root ≤ f P.root
  reach : ∀ r, 0 < r → r < P.top → Chain Q r (f P.root) Q.root
  low : ∀ r, 0 < r → r < P.top → Chain Q r (Q.p Q.n r) (f (P.p P.n r))

namespace Rejoin

theorem mono (w : Rejoin P Q f) (hij : i < j) (hj : j ≤ P.n) : f i < f j := by
  rcases Nat.eq_or_lt_of_le hj with e|e
  · subst j
    rw [w.last]
    have hl := w.before.size (by rw [drop_n];omega : i ≤ P.drop.n)
    rw [drop_n] at hl
    have := w.lq.npos
    omega
  exact w.before.mono hij (by rw [drop_n];omega)

theorem weak (w : Rejoin P Q f) (hij : i ≤ j) (hj : j ≤ P.n) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le hij with e|e
  · rw [e];exact Nat.le_refl _
  exact Nat.le_of_lt (w.mono e hj)

theorem old (w : Rejoin P Q f) (hi : i < P.n) : f i < Q.n := by
  rw [←w.last]
  exact w.mono hi (Nat.le_refl _)

theorem shift (w : Rejoin P Q f) (hi : i ≤ P.n) :
    Emb.extendTurn P Q f (move P.root P.w i) = move Q.root Q.w (f i) := by
  have := w.lp.root_w
  unfold Emb.extendTurn
  by_cases l : i < P.root
  · rw [move_lt l,move_lt (w.left l),if_pos (by omega : i < P.n)]
  have gf := Nat.le_trans w.right (w.weak (by omega : P.root ≤ i) hi)
  rw [move_ge (by omega : P.root ≤ i),if_neg (by omega : ¬i+P.w<P.n),
    Nat.add_sub_cancel,move_ge gf]

theorem moved (w : Rejoin P Q f) (hi : i < P.n) (r : Nat) :
    Chain Q r (f i) (f (P.p i r)) := by
  have c := (w.before.extend (Q.take_pre _)).hit (by rw [drop_n];omega : i ≤ P.drop.n) r
  rw [drop_p hi] at c
  exact c

theorem turn (w : Rejoin P Q f) (mq : Q.Marked) :
    Rejoin P.turn Q.turn (Emb.extendTurn P Q f) := by
  have hn := w.lp.npos
  have ku := w.lp.root_w
  have kv := w.lq.root_w
  have hu := w.lp.lt
  have hv := w.lq.lt
  have old : ∀ i, i < P.n → Emb.extendTurn P Q f i = f i :=
    fun _ h => if_pos h
  have fresh : ∀ i, P.n ≤ i → Emb.extendTurn P Q f i = f (i-P.w)+Q.w :=
    fun _ h => if_neg (Nat.not_lt.mpr h)
  have n : Emb.extendTurn P Q f P.turn.n = Q.turn.n := by
    rw [turn_n,turn_n,fresh _ (by omega),Nat.add_sub_cancel,w.last]
  have root : Emb.extendTurn P Q f P.n = move Q.root Q.w (f P.root) := by
    have eq := w.shift (Nat.le_of_lt hu)
    rw [move_self,ku] at eq
    exact eq
  have reach : ∀ r, 0 < r → r < P.top →
      Chain Q.turn r (Emb.extendTurn P Q f P.n) Q.n := by
    intro r hr hm
    have a := (w.reach r hr hm).turn_move (Nat.le_of_lt (w.old hu)) mq w.lq
    rw [move_self,kv] at a
    rw [root]
    exact a
  have mono : ∀ i j, i < j → j ≤ P.turn.n →
      Emb.extendTurn P Q f i < Emb.extendTurn P Q f j := by
    intro i j hij hj
    rw [turn_n] at hj
    by_cases hj' : j < P.n
    · rw [old i (by omega),old _ hj']
      exact w.mono hij (by omega)
    rw [fresh j (by omega)]
    by_cases hi' : i < P.n
    · rw [old _ hi']
      have := w.old hi'
      have := w.weak (by omega : P.root ≤ j-P.w) (by omega)
      have := w.right
      omega
    rw [fresh _ (by omega)]
    exact Nat.add_lt_add_right (w.mono (by omega) (by omega)) _
  refine ⟨w.lp.turn,w.lq.turn,by rw [w.lp.turn_top,w.lq.turn_top,w.top],?_,n,?_,?_,?_,?_⟩
  · have endi : P.turn.drop.n < P.turn.n := by rw [drop_n,turn_n];omega
    have endb := mono _ _ endi (Nat.le_refl _)
    rw [n] at endb
    refine ⟨by rw [old _ hn,w.before.zero],by rw [Q.turn.drop_n];omega,
      fun hij hj => mono _ _ hij (Nat.le_trans hj (Nat.le_of_lt endi)),?_⟩
    intro i hi r hr
    have hl := Nat.lt_of_le_of_lt hi endi
    rw [drop_p hl]
    apply Chain.cut (hp := Q.turn.take_pre (Q.turn.n-1))
      (hx := by
        have e := mono _ _ hl (Nat.le_refl _)
        rw [n] at e
        change _ ≤ Q.turn.drop.n
        rw [drop_n];omega)
    rcases Nat.lt_trichotomy i P.n with lt|eq|gt
    · rw [old _ lt,turn_old lt,old _ (Nat.lt_of_le_of_lt (P.le _ _) lt)]
      exact (w.moved lt r).turn_old (w.old lt)
    · subst i
      rw [w.lp.turn_seam,seam]
      by_cases hm : r < P.top
      · rw [if_pos hm,old _ (P.lt hn _)]
        apply (reach _ hr hm).trans
        apply Chain.step
        rw [w.lq.turn_seam,seam,if_pos (w.top ▸ hm : r < Q.top)]
        exact (w.low _ hr hm).turn_old (Q.lt w.lq.npos _)
      rw [if_neg hm,old _ (Nat.lt_trans (P.lt w.lp.pos _) hu),root]
      have z := (w.moved hu r).turn_move (Nat.le_of_lt (w.old hu)) mq w.lq
      rw [move_lt (w.left (P.lt w.lp.pos _))] at z
      exact z
    let x := i-P.w
    rw [turn_n] at hl
    have hx : P.root < x := by unfold x;omega
    have hx' : x < P.n := by unfold x;omega
    rw [show i=x+P.w by unfold x;omega,w.lp.turn_copy hx (Nat.le_of_lt hx'),
      ←move_ge (Nat.le_of_lt hx) P.w,w.shift (Nat.le_of_lt hx'),
      w.shift (Nat.le_trans (P.le _ _) (Nat.le_of_lt hx'))]
    exact (w.moved hx' r).turn_move (Nat.le_of_lt (w.old hx')) mq w.lq
  · intro i hi
    rw [w.lp.turn_root] at hi
    rw [w.lq.turn_root,old _ hi]
    exact w.old hi
  · rw [w.lp.turn_root,w.lq.turn_root,root,move_ge w.right]
    have := w.right
    omega
  · rw [w.lp.turn_root,w.lq.turn_root,w.lp.turn_top]
    exact reach
  intro r hr hm
  rw [w.lp.turn_top] at hm
  rw [turn_n,turn_n,w.lq.turn_copy hv (Nat.le_refl _),w.lp.turn_copy hu (Nat.le_refl _),
    w.shift (P.le _ _)]
  exact (w.low _ hr hm).turn_move (Q.le _ _) mq w.lq

theorem terms (w : Rejoin P Q f) (mq : Q.Marked) (k : Nat) :
    ∃ F, Emb (P.expand k) (Q.expand k) F := by
  have aux : ∃ F, Rejoin (P.pump k) (Q.pump k) F := by
    induction k with
    | zero => exact ⟨_,w⟩
    | succ k ih =>
      obtain ⟨F,d⟩ := ih
      exact ⟨_,d.turn (mq.pump w.lq k)⟩
  rw [w.lp.expand,w.lq.expand]
  obtain ⟨_,d⟩ := aux
  exact ⟨_,d.before⟩

variable [R : Rank h]

theorem rank (w : Rejoin P Q f) (mq : Q.Marked) : P ≼ʳ Q := by
  apply Weak.of_terms
  intro k _
  obtain ⟨_,e⟩ := w.terms mq k
  exact (e.rank (mq.expand _)).thenBelow (expand_below w.lq.npos _)

end Rejoin
end BM.Table
