import BMOfferDelay
/-! The shortened terminal edge is used only after a turn. A cover of
the proper prefix maps the source anchor to an auxiliary hat, while the
target controller points to the earlier real anchor. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure HatCover (P Q : Table h) (d : Nat) (f : Nat → Nat) : Prop where
  left : P.Live
  right : Q.Live
  mark : Q.Marked
  top : Q.top = P.top
  last : f P.n = Q.n
  zero : f 0 = 0
  mono : ∀ ⦃i j⦄, i < j → j ≤ P.n → f i < f j
  root : f P.root = Q.root+d
  early : ∀ ⦃i⦄, i < P.root → f i < Q.root
  edge : ∀ ⦃i⦄, i ≤ P.n → ∀ ⦃r⦄, 0 < r → (i = P.n → r < P.top) →
    Chain Q r (f i) (f (P.p i r))
  real : ∀ ⦃r⦄, 0 < r → r ≤ P.top → Chain Q r Q.root (f (P.p P.root r))
  low : ∀ ⦃r⦄, 0 < r → r ≤ P.top → Q.p (Q.root+d) r = Q.root
  high : ∀ ⦃r⦄, P.top < r → Q.p (Q.root+d) r = f (P.p P.root r)

namespace HatCover

theorem size (w : HatCover P Q d f) (hi : i < P.n) : f i < Q.n := by
  rw [←w.last];exact w.mono hi (Nat.le_refl _)

theorem bound (w : HatCover P Q d f) : Q.root+d < Q.n := by
  rw [←w.root];exact w.size w.left.lt

theorem old (w : HatCover P Q d f) (hi : i ≤ P.root) :
    Emb.extendTurn P Q f i = f i :=
  if_pos (Nat.lt_of_le_of_lt hi w.left.lt)

theorem carry (w : HatCover P Q d f) (hi : i ≤ P.n) :
    Emb.extendTurn P Q f (move P.root P.w i) = move Q.root Q.w (f i) := by
  have h := w.left.root_w
  rcases Nat.lt_or_ge i P.root with lt|ge
  · rw [move_lt lt,w.old (Nat.le_of_lt lt),move_lt (w.early lt)]
  have u : Q.root ≤ f i := by
    rcases Nat.eq_or_lt_of_le ge with eq|l
    · rw [←eq,w.root];omega
    have := w.mono l hi
    rw [w.root] at this;omega
  rw [move_ge ge,move_ge u,Emb.extendTurn,if_neg (by omega : ¬i+P.w < P.n),Nat.add_sub_cancel]

theorem middle (w : HatCover P Q d f) :
    Emb.extendTurn P Q f P.n = Q.n+d := by
  have t := w.carry (Nat.le_of_lt w.left.lt)
  rw [move_self,w.left.root_w,w.root,move_ge (Nat.le_add_right _ _)] at t
  rw [t];have := w.right.root_w;omega

theorem forward (w : HatCover P Q d f) :
    Emb.extendTurn P Q f P.turn.n = Q.turn.n := by
  rw [turn_n,turn_n,Emb.extendTurn,if_neg (by omega : ¬P.n+P.w<P.n),
    Nat.add_sub_cancel,w.last]

theorem monotone (w : HatCover P Q d f) (hi : i < j) (hv : j ≤ P.turn.n) :
    Emb.extendTurn P Q f i < Emb.extendTurn P Q f j := by
  rw [turn_n] at hv
  unfold Emb.extendTurn
  have hp := w.left.root_w
  have hq := w.right.root_w
  split <;> split
  · exact w.mono hi (by omega)
  · rename_i h h'
    have small := w.size h
    have hj : P.root ≤ j-P.w := by omega
    have le : Q.root ≤ f (j-P.w) := by
      rcases Nat.eq_or_lt_of_le hj with eq|lt
      · rw [←eq,w.root];omega
      have := w.mono lt (by omega)
      rw [w.root] at this;omega
    omega
  · omega
  exact Nat.add_lt_add_right (w.mono (by omega) (by omega)) _

end HatCover
end BM.Table
