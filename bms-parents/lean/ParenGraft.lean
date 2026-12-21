import ParenCompact
/-!
Translate a first-child subtree onto a new background. An
exception at the very last retained cell is allowed. It is
used exactly when a branch returns to an earlier breakpoint.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def squash (t d k x : Nat) := if x<d then min x t else x+k

def Clean (t i d x : Nat) := x<t ∨ x=i ∨ d≤x

theorem squash_mono (t d k : Nat) (e : a ≤ b) : squash t d k a ≤ squash t d k b := by
  unfold squash;split <;> split <;> omega

theorem squash_lt (hd : t<d) (e : x<t) (k : Nat) : squash t d k x=x := by
  unfold squash;rw [if_pos (by omega),Nat.min_eq_left (by omega)]

theorem squash_hi (t k : Nat) (e : d≤x) : squash t d k x=x+k := by
  unfold squash;rw [if_neg (by omega)]

theorem squash_mid (e : t≤x) (l : x<d) (k : Nat) : squash t d k x=t := by
  unfold squash;rw [if_pos l,Nat.min_eq_right e]

theorem Clean.inj (a' : Clean t i d a) (b' : Clean t i d b)
    (ti : t≤i) (id' : i<d) (e : squash t d k a=squash t d k b) : a=b := by
  unfold Clean at *
  unfold squash at e
  split at e <;> split at e <;> omega

def graft (P : Table h) (d j k t s : Nat) :=
  build h (j+k) fun y r => if y<d+k then P.p y r
    else if y=j+k ∧ s<r then 0 else squash t d k (P.p (y-k) r)

@[simp] theorem graft_n (P : Table h) (d j k t s : Nat) :
    (P.graft d j k t s).n=j+k := rfl

theorem graft_old (P : Table h) (s t : Nat) (dj : d≤j) (xy : x<d+k) (r : Nat) :
    (P.graft d j k t s).p x r=P.p x r := by
  by_cases z : x=0
  · rw [z,zero,zero]
  by_cases b : r=0
  · rw [b,base,base]
  by_cases e : r≤h
  · rw [graft,build_p (by omega : x≤j+k) (by omega) e
      (by rw [if_pos xy];exact P.lt (by omega) _),if_pos xy]
  rw [above _ (by omega : h<r),above _ (by omega : h<r)]

theorem graft_new (P : Table h) (t k s : Nat) (dx : d≤x) (xj : x≤j) (dp : 0<d) (hr : 0<r) :
    (P.graft d j k t s).p (x+k) r =
      if x=j ∧ s<r then 0 else squash t d k (P.p x r) := by
  by_cases e : r≤h
  · rw [graft,build_p (by omega : x+k≤j+k) hr e (by
      rw [if_neg (by omega : ¬x+k<d+k),Nat.add_sub_cancel]
      have := P.lt (by omega : 0<x) r
      unfold squash;split
      · omega
      split <;> omega),
      if_neg (by omega : ¬x+k<d+k),Nat.add_sub_cancel]
    simp only [Nat.add_left_inj]
  rw [above _ (by omega : h<r),above _ (by omega : h<r)]
  unfold squash;rw [if_pos dp];split <;> omega

structure Graft (P : Table h) (i d j k t m s : Nat) : Prop where
  good : P.Good
  pos : 0<t
  ti : t≤i
  left : i<d
  dj : d≤j
  endAt : j≤P.n
  frozen : d+k-1 ≤ P.n
  width : j-d+t < d+k
  high : 1<m
  cut : 1<s
  branch : Chain P 1 (d+k-1) t
  link : Chain P (m-1) i t
  joint : Chain P m i t ∨ P.Tie (m-1) t i
  head : P.p d 1=i
  tree : ∀ ⦃x⦄, d<x → x≤j → d≤P.p x 1
  bound : ∀ ⦃x r⦄, d≤x → x≤j → 0<r → (x=j → r≤s) → P.p x r=i → r≤m
  free : ∀ ⦃x r⦄, d≤x → x≤j → 0<r → (x=j → r≤s) → Clean t i d (P.p x r) ∨
    x=j ∧ r=s ∧ s≤m ∧ t≤P.p j s ∧ P.p j s<i ∧ Chain P s (P.p j (s-1)) i

namespace Graft

theorem td (w : Graft P i d j k t m s) : t<d := Nat.lt_of_le_of_lt w.ti w.left

theorem dp (w : Graft P i d j k t m s) : 0<d := Nat.lt_trans w.pos w.td

theorem ord (w : Graft P i d j k t m s) : P.Ordinary := w.good.ordinary

theorem old (w : Graft P i d j k t m s) (hx : x<d+k) (r : Nat) :
    (P.graft d j k t s).p x r=P.p x r := P.graft_old _ _ w.dj hx r

theorem cell (w : Graft P i d j k t m s) (dx : d≤x) (xj : x≤j) (hr : 0<r)
    (lo : x=j → r≤s) :
    (P.graft d j k t s).p (x+k) r=squash t d k (P.p x r) := by
  rw [P.graft_new _ _ _ dx xj w.dp hr,if_neg (by omega)]

theorem clear (w : Graft P i d j k t m s) (hi : s<r) :
    (P.graft d j k t s).p (j+k) r=0 := by
  rw [P.graft_new _ _ _ w.dj (Nat.le_refl _) w.dp (by omega),if_pos ⟨rfl,hi⟩]

theorem clean (w : Graft P i d j k t m s) (dx : d≤x) (xj : x≤j) (hr : 0<r)
    (lo : x=j → r<s) : Clean t i d (P.p x r) := by
  rcases w.free dx xj hr (by omega) with g|⟨a,b,_⟩
  · exact g
  omega

theorem start (w : Graft P i d j k t m s) :
    (P.graft d j k t s).p (d+k) 1=t := by
  rw [w.cell (Nat.le_refl _) w.dj (by omega) (by have := w.cut;omega),w.head,
    squash_mid w.ti w.left]

end Graft
end BM.Table
