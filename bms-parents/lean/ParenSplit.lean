import ParenFenceRank
import BMSplitRank
/-!
Locate the last crossed interval containing an incoming edge
at row t+1. The insertion itself is shared with the level algorithm.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


def fenceEnd (P : Table h) (a t : Nat) := P.nextWall a (P.lastRef a (t+1))

structure Dock (P : Table h) (a t l : Nat) : Prop extends Wall P a l where
  mp : P.Marked
  pos : 0 < a
  row : 0 < t
  highest : t+1 ≤ P.incoming a
  data : ∃ d b, Pin (P.take l) a t d b
  late : ∀ ⦃x r⦄, l < x → t < r → P.p x r ≠ a

theorem marked_hit (mp : P.Marked) (ha : 0 < a) (hr : 0 < r)
    (e : r ≤ P.incoming a) : a < P.lastRef a r := by
  obtain ⟨x,hx,hx',eq⟩ := incoming_of_edge ha (show 0 < P.incoming a by omega)
  have c := mp.mono hx' (.one _ _ _) e
  rw [eq] at c
  obtain ⟨y,_,hy,hy'⟩ := c.direct hx
  exact Nat.lt_of_lt_of_le hy (lastRef_hi ha hr hy')

theorem Wall.late (w : Wall P a l) (mp : P.Marked) (ha : 0 < a)
    (hs : 0 < s) (hl : P.lastRef a s ≤ l) (hx : l < x) (hr : s ≤ r) :
    P.p x r ≠ a := by
  intro eq
  have hx' := (P.bound (by omega : 0 < r) (show P.p x r ≠ 0 by omega)).1
  have c := mp.mono hx' (.one _ _ _) hr
  rw [eq] at c
  have := w.base
  obtain ⟨y,d,hy,hy'⟩ := c.direct (by omega)
  exact w.stop hx hx' hy (Nat.le_trans (lastRef_hi ha hs hy') hl) (mp.mono hx' d hs)

theorem Dock.find (mp : P.Marked) (h1 : 0 < a) (ht : 0 < t) (e : t+1 ≤ P.incoming a) :
    Dock P a t (P.fenceEnd a t) := by
  have hb := marked_hit mp h1 (show 0 < t+1 by omega) e
  have seg := P.segment hb (P.lastRef_le _ _)
  refine ⟨seg.right,mp,h1,ht,e,⟨P.prevWall a (P.lastRef a (t+1)),P.lastRef a (t+1),?_⟩,fun _ _ hx hr =>
    seg.right.late mp h1 (Nat.succ_pos _) seg.le hx hr⟩
  have hh : (P.take (P.fenceEnd a t)).n = P.fenceEnd a t := Nat.min_eq_left seg.right.le
  refine ⟨h1,ht,seg.left.base,seg.gt,by rw [hh];exact seg.le,?_,?_,mp.take _⟩
  · rw [P.take_p (show P.lastRef a (t+1) ≤ P.fenceEnd a t from seg.le),
      lastRef_hit (Nat.lt_trans h1 hb)]
  rw [hh];exact seg.twig.take (Nat.le_refl _)

theorem Dock.lt (w : Dock P a t l) : a < l := by
  obtain ⟨_,_,d⟩ := w.data
  have := d.lt
  rw [take_n] at this;omega

theorem Dock.hh (w : Dock P a t l) : t+1 ≤ h := Nat.le_trans w.highest (P.incoming_le a)

structure Fence (P Q : Table h) (a t l : Nat) : Prop extends Dock P a t l where
  len : Q.n = P.n+1
  old : ∀ {i}, i ≤ a → ∀ r, Q.p i r = P.p i r
  tip : ∀ r, 0 < r → Q.p (a+1) r = if r ≤ t then a else P.p a r
  shift : ∀ {i}, a < i → i ≤ P.n → ∀ r, 0 < r →
    Q.p (i+1) r = move (P.limit a t l i r) 1 (P.p i r)

theorem Dock.run (w : Dock P a t l) : Fence P (P.separate a t l) a t l := by
  have hh := w.hh
  have hl := w.le
  have ha := w.lt
  have hp := w.pos
  refine ⟨w,rfl,?_,?_,?_⟩
  · intro i hi r
    by_cases e : i = 0
    · simp [e]
    by_cases e : r = 0
    · simp [e]
    by_cases hr : h < r
    · rw [above _ hr,above _ hr]
    unfold separate
    rw [build_p (by omega) (by omega) (by omega)]
    · rw [if_pos hi]
    rw [if_pos hi]
    exact P.lt (by omega) _
  · intro r hr
    by_cases he : h < r
    · rw [if_neg (by omega : ¬ r ≤ t),above _ he,above _ he]
    unfold separate
    rw [build_p (by omega) hr (by omega)]
    · simp [Nat.not_succ_le_self]
    simp only [Nat.not_succ_le_self,↓reduceIte]
    split
    · omega
    exact Nat.lt_succ_of_le (P.le _ _)
  intro i hi hi' r hr
  by_cases he : h < r
  · rw [above _ he,above _ he,move_lt]
    unfold limit;split <;> omega
  unfold separate
  rw [build_p (by omega) hr (by omega)]
  · rw [if_neg (by omega : ¬i+1 ≤ a),if_neg (by omega : ¬i+1 = a+1),Nat.add_sub_cancel]
  rw [if_neg (by omega : ¬i+1 ≤ a),if_neg (by omega : ¬i+1 = a+1),Nat.add_sub_cancel]
  exact Nat.lt_of_le_of_lt (move_high _ _ _) (Nat.add_lt_add_right (P.lt (by omega) _) _)

namespace Fence

theorem low (w : Fence P Q a t l) (hr : 0 < r) (ht : r ≤ t) : Q.p (a+1) r = a := by
  rw [w.tip _ hr,if_pos ht]

theorem high (w : Fence P Q a t l) (hr : t < r) : Q.p (a+1) r = P.p a r := by
  rw [w.tip _ (by omega : 0 < r),if_neg (by omega : ¬r ≤ t)]

theorem inner (w : Fence P Q a t l) (hi : a < i) (hi' : i < l) (hr : 0 < r) :
    Q.p (i+1) r = move a 1 (P.p i r) := by
  rw [w.shift hi (Nat.le_trans (Nat.le_of_lt hi') w.le) _ hr]
  simp [limit,Nat.le_of_lt hi',Nat.ne_of_lt hi']

theorem outer (w : Fence P Q a t l) (hi : l < i) (hi' : i ≤ P.n) (hr : 0 < r) :
    Q.p (i+1) r = move (a+1) 1 (P.p i r) := by
  rw [w.shift (Nat.lt_trans w.lt hi) hi' _ hr]
  simp [limit,Nat.not_le_of_lt hi]

theorem last (w : Fence P Q a t l) (hr : 0 < r) :
    Q.p (l+1) r =
      if r = (P.take l).top ∧ (P.take l).Except a t then a else move a 1 (P.p l r) := by
  have hl : (P.take l).n = l := by rw [take_n,Nat.min_eq_left w.le]
  rw [w.shift w.lt w.le _ hr]
  by_cases e : r = (P.take l).top ∧ (P.take l).Except a t
  · have d := e.2.1
    have live : (P.take l).Live := by unfold Live;omega
    rw [live.root_eq,hl,P.take_p (Nat.le_refl _),←e.1] at d
    simp [limit,e.1,e.2,show P.p l (P.take l).top = a from e.1 ▸ d,move_lt (Nat.lt_succ_self _)]
  simp [limit,e]

theorem twin (w : Fence P Q a t l) :
    Twin (P.take l) (Q.take (l+1)) a t := by
  have h1 : (P.take l).n = l := by rw [take_n,Nat.min_eq_left w.le]
  have h2 : (Q.take (l+1)).n = l+1 := by rw [take_n,Nat.min_eq_left (by
    rw [w.len];exact Nat.add_le_add_right w.le _)]
  have ha := w.lt
  refine ⟨w.pos,by omega,by omega,?_,?_,?_,?_⟩
  · intro i hi r
    rw [Q.take_p (by omega : i ≤ l+1),P.take_p (by omega : i ≤ l),w.old hi]
  · intro r hr
    rw [Q.take_p (by omega : a+1 ≤ l+1),P.take_p (by omega : a ≤ l),w.tip _ hr]
  · intro i hi hi' r hr
    rw [Q.take_p (by omega : i+1 ≤ l+1),P.take_p (by omega : i ≤ l),w.inner hi (by omega) hr]
  intro r hr
  rw [h1,h2,Q.take_p (Nat.le_refl _),P.take_p (Nat.le_refl _),w.last hr]

theorem slot (w : Fence P Q a t l) : Slot P Q a t l (l+1) := by
  have hl := w.le
  have ha := w.lt
  have hq := w.len
  refine ⟨w.base,by omega,hl,by omega,by omega,fun e => (w.old e.le _).symm,?_⟩
  intro u hu hv r hr
  have hi : l < l+u := by omega
  have he : l+u ≤ P.n := by omega
  rw [show l+1+u=l+u+1 by omega,w.outer hi he hr]
  by_cases hy : P.p (l+u) r ≤ l
  · have le := w.toWall.limit w.mp hi he hr hy
    rw [move_lt (by omega : P.p (l+u) r < a+1)]
    apply Link.fixed
    rcases Nat.eq_or_lt_of_le le with e|e
    · exact .inr ⟨e,.inr (Nat.le_of_not_gt fun ht => w.late hi ht e)⟩
    exact .inl e
  rw [move_ge (by omega : a+1 ≤ P.p (l+u) r)]
  exact .inr ⟨P.p (l+u) r-l,by omega,by omega,by omega⟩

theorem lim_lo (_w : Fence P Q a t l) : a ≤ P.limit a t l i r := by
  unfold limit;split <;> omega

theorem lim_hi (_w : Fence P Q a t l) : P.limit a t l i r ≤ a+1 := by
  unfold limit;split <;> omega

theorem more (w : Fence P Q a t l) (hi : a < i) (hi' : i ≤ P.n)
    (hr : 0 < r) (hp : a < P.p i r) : Q.p (i+1) r = P.p i r + 1 := by
  rw [w.shift hi hi' _ hr,move_ge (Nat.le_trans w.lim_hi hp)]

theorem less (w : Fence P Q a t l) (hi : a < i) (hi' : i ≤ P.n)
    (hr : 0 < r) (hp : P.p i r < a) : Q.p (i+1) r = P.p i r := by
  rw [w.shift hi hi' _ hr,move_lt (Nat.lt_of_lt_of_le hp w.lim_lo)]

theorem after (w : Fence P Q a t l) (hi : a < i) (hi' : i ≤ P.n) (hr : 0 < r)
    (hp : a < y) : Q.p (i+1) r = y+1 ↔ P.p i r = y := by
  by_cases hl : a < P.p i r
  · rw [w.more hi hi' hr hl];omega
  rw [w.shift hi hi' _ hr]
  have := move_high (P.limit a t l i r) 1 (P.p i r)
  omega

theorem control (w : Fence P Q a t l) (hi : a < i) (hi' : i ≤ P.n) :
    Q.control (i+1) = P.control i := by
  apply control_unique
  · by_cases hz : P.control i = 0
    · exact .inl hz
    right
    rw [w.shift hi hi' _ (Nat.pos_of_ne_zero hz)]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (P.at_control hz))
      (move_low _ _ _))
  intro r hr
  rw [w.shift hi hi' _ (by omega),P.above_control hr,move_lt (Nat.lt_of_lt_of_le w.pos w.lim_lo)]

theorem forward (w : Fence P Q a t l) (hx : x ≤ P.n) (c : Chain P 1 x y) :
    Chain Q 1 (move (a+1) 1 x) (move (a+1) 1 y) := by
  apply c.map
  intro i _ hi
  by_cases he : i ≤ a
  · rw [move_lt (by omega : i < a+1),move_lt (by have := P.le i 1;omega : P.p i 1 < a+1),
      ← w.old he]
    exact .one _ _ _
  rw [move_ge (by omega : a+1 ≤ i)]
  apply Chain.step
  rw [w.shift (by omega) (by omega) _ (by omega)]
  by_cases e : i ≤ l ∧ ¬(i = l ∧ 1 = (P.take l).top ∧ (P.take l).Except a t)
  · unfold limit
    rw [if_pos e]
    rcases Nat.lt_trichotomy (P.p i 1) a with lt|eq|gt
    · rw [move_lt lt,move_lt (by omega : P.p i 1 < a+1)];exact .refl _
    · rw [eq,move_self,move_lt (Nat.lt_succ_self _)]
      apply Chain.step
      rw [w.low (by omega : 0 < 1) w.row];exact .refl _
    rw [move_ge (Nat.le_of_lt gt),move_ge gt];exact .refl _
  unfold limit;rw [if_neg e];exact .refl _

theorem backward (w : Fence P Q a t l) (hx : x ≤ P.n) (hy : a < y)
    (c : Chain Q 1 (x+1) (y+1)) : Chain P 1 x y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have := c.le
    by_cases e : x = y
    · rw [e];exact .refl _
    have z := c.next (by omega)
    have hp := z.le
    rw [w.shift (by omega) hx _ (by omega)] at hp
    have := move_high (P.limit a t l x 1) 1 (P.p x 1)
    rw [w.more (by omega) hx (by omega) (by omega)] at z
    exact .step (ih _ (P.lt (by omega) _) (Nat.le_trans (P.le _ _) hx) z)


theorem marked (w : Fence P Q a t l) : Q.Marked :=
  w.slot.flip.marked w.mp (w.twin.marked (w.mp.take _))

theorem rank [R : Rank h] (w : Fence P Q a t l) : P ≈ʳ Q := by
  obtain ⟨d,b,z⟩ := w.data
  exact z.extend w.twin w.slot w.mp

end Fence
end BM.Table
