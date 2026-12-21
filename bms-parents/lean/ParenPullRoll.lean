import ParenPullCap
/-!
Compare individual cells of the two cropped expansions.
A copied old column lies entirely before n. In particular a
direct reference to t in that copy has already moved with it.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem redirect_move (ht : t<a) (hu : u<a) (d y : Nat) :
    move a d (redirect t u y)=redirect t u (move a d y) := by
  unfold redirect move
  repeat' first | split | omega

namespace TurnBack

theorem fresh (w : TurnBack P Q n t m u) : Q.Live := by
  unfold Live;rw [w.ht];exact w.ready

theorem widthEq (w : TurnBack P Q n t m u) : Q.w=P.w := by
  unfold Table.w;rw [w.len,w.rootEq]

theorem body (w : TurnBack P Q n t m u) (hi : P.root < i) (hu : i<P.n)
    (hj : 0<j) (cap : i+j*P.w+t < n+n) (hr : 0<r) :
    move P.root (j*P.w) (Q.p i r) = redirect t u (move P.root (j*P.w) (P.p i r)) := by
  rw [w.old hu]
  have h := w.before
  have := w.lt
  by_cases e : n ≤ P.root
  · rw [P.repin_new w.pos w.lt (by omega : n ≤ i) hr,
      redirect_move (by omega : t<P.root) (by omega : u<P.root)]
  have := w.root_le w.ready (by omega)
  have l := w.toBand.old w.ready (by omega : P.root<n) hj cap
  rw [P.repin_old _ _ l,redirect,if_neg]
  have := w.ready.root_w
  have := w.start
  have z := Nat.mul_le_mul_right P.w hj
  rw [Nat.one_mul] at z
  unfold move;split <;> omega

theorem head (w : TurnBack P Q n t m u) (_hi : P.top ≤ r) (hr : 0<r) :
    Q.p P.root r = redirect t u (P.p P.root r) := by
  rw [w.old w.ready.lt]
  rcases Nat.lt_or_ge P.root n with e|e
  · have := w.root_le w.ready e
    have := P.lt w.ready.pos r
    rw [P.repin_old _ _ e,redirect,if_neg (by omega)]
  exact P.repin_new w.pos w.lt e hr

theorem link (w : TurnBack P Q n t m u) (hi : r < P.top) (hr : 0<r)
    (cap : P.root+(j+1)*P.w+t<n+n) :
    move P.root (j*P.w) (Q.p P.n r) = redirect t u (move P.root (j*P.w) (P.p P.n r)) := by
  rw [w.low hi,P.repin_new w.pos w.lt w.start hr]
  rcases Nat.lt_or_ge P.root n with e|e
  · have eq : j=0 := by
      by_cases h : 0 < j
      · rw [w.ready.head_succ] at cap
        have := w.toBand.old w.ready e h cap
        have := w.start;omega
      omega
    simp [eq]
  exact redirect_move (by have := w.before;omega) (by have := w.lt;omega) _ _

theorem roll (w : TurnBack P Q n t m u) (cap : x+t<n+n) :
    Q.roll x = (P.roll x).repin n t u := by
  have l := w.ready
  have f := w.fresh
  refine Table.ext (by rw [repin_n,l.roll_n,f.roll_n]) ?_
  intro i _ hi r hr _
  rw [f.roll_n] at hi
  have j : i ≤ (P.expand x).n := by
    apply Nat.le_trans _ (((P.expand x).take_pre x).le)
    change i ≤ (P.roll x).n
    rw [l.roll_n];exact hi
  rw [Table.roll,(Q.expand x).take_p hi]
  by_cases h : i < P.n
  · rw [expand_old (by rw [w.len];exact h : i < Q.n),w.old h]
    rcases Nat.lt_or_ge i n with z|z
    · rw [P.repin_old _ _ z,(P.roll x).repin_old _ _ z,Table.roll,(P.expand x).take_p hi,
        expand_old h]
    rw [P.repin_new w.pos w.lt z hr,(P.roll x).repin_new w.pos w.lt z hr,
      Table.roll,(P.expand x).take_p hi,expand_old h]
  rw [(P.roll x).repin_new w.pos w.lt (by have := w.start;omega : n ≤ i) hr,
    Table.roll,(P.expand x).take_p hi]
  obtain ⟨d,b,hd,hb,hb',rfl⟩ := l.block (by have := l.lt;omega : P.root ≤ i) j
  obtain _|d := d
  · simp only [Nat.zero_mul,Nat.add_zero] at h;omega
  rw [←w.widthEq]
  rcases Nat.eq_or_lt_of_le hb with z|z
  · subst b
    rw [←w.rootEq]
    rcases Nat.lt_or_ge r P.top with lo|up
    · rw [f.expand_link hd (by rwa [w.ht] : r<Q.top),w.widthEq,w.rootEq,
        l.expand_link hd lo,w.len,w.link lo hr (by omega)]
    rw [f.expand_head hd (by rwa [w.ht] : Q.top ≤ r),w.widthEq,w.rootEq,
      l.expand_head hd up,w.head up hr]
  rw [f.expand_copy (by rwa [w.rootEq] : Q.root < b) (by rwa [w.len] : b<Q.n) hd,
    w.widthEq,w.rootEq,l.expand_copy z hb' hd,w.body z hb' (by omega : 0<d+1) (by omega) hr]

end TurnBack
end BM.Table
