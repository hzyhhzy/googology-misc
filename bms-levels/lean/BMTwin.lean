import BMInnerCut
/-!
The one exception to retargeting a whole subtree is its last control.
This permits an outside cut to remain on the original anchor.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

def Except (P : Table h) (a t : Nat) := P.root = a ∧ P.top ≤ t

instance : Decidable (Except P a t) := inferInstanceAs (Decidable (P.root = a ∧ P.top ≤ t))

structure Twin (P Q : Table h) (a t : Nat) : Prop where
  pos : 0 < a
  lt : a < P.n
  len : Q.n = P.n+1
  old : ∀ {i}, i ≤ a → ∀ r, Q.p i r = P.p i r
  tip : ∀ r, 0 < r → Q.p (a+1) r = if r ≤ t then a else P.p a r
  copy : ∀ {i}, a < i → i < P.n → ∀ r, 0 < r → Q.p (i+1) r = move a 1 (P.p i r)
  last : ∀ r, 0 < r → Q.p Q.n r =
    if r = P.top ∧ P.Except a t then a else move a 1 (P.p P.n r)

namespace Twin

theorem bg (w : Twin P Q a t) : Q.take a = P.take a :=
  take_same _ (by have := w.lt;rw [w.len];omega) (Nat.le_of_lt w.lt) (fun _ hi => w.old hi)

theorem bottom (w : Twin P Q a t) : Clone P.drop Q.drop a t := by
  have := w.lt
  have := w.len
  refine ⟨w.pos,by rw [drop_n];omega,by rw [drop_n,drop_n];omega,?_,?_,?_⟩
  · intro i hi r
    rw [drop_p (by omega : i < Q.n),drop_p (by omega : i < P.n),w.old hi]
  · intro r hr
    rw [drop_p (by omega : a+1 < Q.n),drop_p w.lt,w.tip _ hr]
  intro i hi hi' r hr
  rw [drop_n] at hi'
  rw [drop_p (by omega : i+1 < Q.n),drop_p (by omega : i < P.n),w.copy hi (by omega) _ hr]

theorem full (w : Twin P Q a t) (e : ¬ P.Except a t) : Clone P Q a t := by
  refine ⟨w.pos,Nat.le_of_lt w.lt,w.len,fun h => w.old h,w.tip,?_⟩
  intro i hi hi' r hr
  rcases Nat.eq_or_lt_of_le hi' with h|h
  · subst i
    rw [← w.len,w.last _ hr,if_neg (fun x => e x.2)]
  exact w.copy hi h _ hr

theorem low (w : Twin P Q a t) (hr : 0 < r) (hm : r < P.top) :
    Q.p Q.n r = move a 1 (P.p P.n r) := by
  rw [w.last _ hr,if_neg (by omega : ¬(r = P.top ∧ P.Except a t))]

theorem late (w : Twin P Q a t) (hr : P.top < r) : Q.p Q.n r = 0 := by
  rw [w.last _ (by omega : 0 < r),if_neg (by omega : ¬(r = P.top ∧ P.Except a t)),
    top_zero hr,move_lt w.pos]

theorem tops (w : Twin P Q a t) : Q.top = P.top := by
  apply Q.control_unique
  · by_cases hl : P.Live
    · right
      rw [w.last _ hl,←hl.root_eq]
      split
      · exact Nat.ne_of_gt w.pos
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hl.pos (move_low _ _ _))
    left;unfold Live at hl;omega
  exact fun _ hr => w.late hr

theorem live (w : Twin P Q a t) (hl : P.Live) : Q.Live := by
  unfold Live;rw [w.tops];exact hl

theorem root (w : Twin P Q a t) (hl : P.Live) : Q.root =
    if P.Except a t then a else move a 1 P.root := by
  rw [(w.live hl).root_eq,w.tops,w.last _ hl,←hl.root_eq]
  simp

theorem regular (w : Twin P Q a t) (hl : P.Live) (hu : P.root ≤ a)
    (lim : P.root = a → P.top ≤ t) : Q.root = P.root := by
  rw [w.root hl]
  rcases Nat.eq_or_lt_of_le hu with h|h
  · rw [if_pos (show P.Except a t from ⟨h,lim h⟩),h]
  rw [move_lt h,if_neg (show ¬P.Except a t from fun d => Nat.ne_of_lt h d.1)]

theorem path (w : Twin P Q a t) (hr : 0 < r) (ht : r ≤ t) : Chain Q r (a+1) a := by
  apply Chain.step
  rw [w.tip _ hr,if_pos ht]
  exact .refl _

theorem rejoins (w : Twin P Q a t) (hl : P.Live) (e : P.Except a t) :
    Rejoin P Q (move a 1) := by
  have hq : Q.root = a := by rw [w.root hl,if_pos e]
  have h := w.lt
  refine ⟨hl,w.live hl,w.tops.symm,w.bottom.rebase.toEmb,?_,?_,?_,?_,?_⟩
  · rw [move_ge (Nat.le_of_lt h),w.len]
  · intro i hi
    rw [e.1] at hi
    rw [move_lt hi,hq]
    exact hi
  · rw [e.1,hq,move_self];omega
  · intro r hr hm
    rw [e.1,hq,move_self]
    exact w.path hr (Nat.le_trans (Nat.le_of_lt hm) e.2)
  intro r hr hm
  rw [w.low hr hm]
  exact .refl _

variable [R : Rank h]

theorem lower (w : Twin P Q a t) (hl : P.Live) (mq : Q.Marked) : P ≼ʳ Q := by
  by_cases e : P.Except a t
  · exact (w.rejoins hl e).rank mq
  exact (w.full e).rebase.toEmb.rank mq

end Twin
end BM.Table
