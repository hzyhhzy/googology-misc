import ParenMount
/-!
Contract locally only when the subtree has a link into
[u,i). Read back the row-m search and upper suffix of the
new endpoint from the original coordinates.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def prune (P : Table h) (m u i j d : Nat) :=
  if P.escapeCol u i d j=0 then j else
    (P.bough u i d j).compact (d+P.offset u i d) i m - P.offset u i d

def segmentCap (P : Table h) (u i j d y r : Nat) :=
  (P.bough u i d j).capAt (y+P.offset u i d) r i

variable [R : Rank h]

structure Pruned (P : Table h) (m t u i j d y : Nat) : Prop extends Leg P m t u i j d where
  dy : d≤y
  yj : y≤j
  nearEnd : Chain P m (P.p y (m-1)) i
  sameEnd : P.Tie (m-1) t y
  short : Tucked (P.mounted m u i d j) (P.segmentCap u i j d y m) (d+P.offset u i d-1)
  fair : P.escapeCol u i d j≠0 →
    Fair (P.segmentCap u i j d y m) (d+P.offset u i d) i m

omit R in
theorem Leg.readNear (w : Leg P m t u i j d) (dy : d≤y) (yj : y≤j)
    (c : Chain (P.bough u i d j) m
      ((P.bough u i d j).p (y+P.offset u i d) (m-1)) i) :
    Chain P m (P.p y (m-1)) i := by
  have hr : 0<m-1 := by have := w.high;omega
  rw [w.read dy yj hr] at c
  rcases w.safe dy (Nat.le_trans yj w.jn) hr with l|e|l
  · rw [squash_lt w.arm.gt l] at c;have := c.le;omega
  · rw [e];exact .refl _
  rw [squash_hi _ _ l] at c
  have lt := P.lt (by have := w.arm.gt;omega : 0<y) (m-1)
  apply w.graft.back' (.inr ⟨rfl,rfl⟩) l (by omega) (by omega)
  rw [squash_mid (Nat.le_refl _) w.arm.gt];exact c

omit R in
theorem Leg.readTie (w : Leg P m t u i j d) (gt : u<i) (dy : d≤y) (yj : y≤j)
    (c : (P.bough u i d j).Tie (m-1) i (y+P.offset u i d)) :
    P.Tie (m-1) t y := by
  intro r hr
  have hi := w.arm.gt
  have e := c r hr
  rw [w.read dy yj (by omega)] at e
  change _=(P.graft d j (P.offset u i d) i (h+1)).p i r at e
  rw [w.graft.old (by omega : i<d+P.offset u i d),w.same w.src gt r hr] at e
  have sm := Nat.lt_of_lt_of_le (P.lt w.pos r) w.tu
  apply (w.safe dy (Nat.le_trans yj w.jn) (by omega : 0<r)).inj
    (.inl (by omega)) (Nat.le_refl _) hi (k:=P.offset u i d)
  rw [squash_lt hi (by omega : P.p t r<i),e]

theorem Leg.pruned (w : Leg P m t u i j d) : Pruned P m t u i j d (P.prune m u i j d) := by
  unfold prune
  split
  · rename_i eq
    refine ⟨w,w.dj,Nat.le_refl _,w.rejoin,w.endTie,Tucked.refl w.mountedMark ?_,
      fun ne => False.elim (ne eq)⟩
    unfold mounted;rw [w.crown.n];have := w.dj;have := w.arm.gt;omega
  rename_i ne
  have gt := (w.escape ne).ui'
  let L := P.bough u i d j
  let k := P.offset u i d
  have a : Bloom L (d+k) i m L.n := w.bloom gt
  have z := a.contract_self
  have lo := z.point.lo
  have hi := z.point.up
  have l : L.n=j+k := rfl
  let y := L.compact (d+k) i m-k
  have eq : L.compact (d+k) i m=y+k := by unfold y;omega
  rw [eq] at z lo hi
  change Pruned P m t u i j d y
  exact ⟨w,by omega,by omega,w.readNear (by omega) (by omega) z.point.near,
    w.readTie gt (by omega) (by omega) z.point.tie,z.local_rank,fun _ => z.fair⟩

namespace Pruned

theorem pathEnd (w : Pruned P m t u i j d y) : Chain P (m-1) (P.p y (m-1)) i :=
  w.mp.mono (Nat.le_trans (P.le _ _) (Nat.le_trans w.yj w.jn)) w.nearEnd (Nat.sub_le _ _)

theorem lowerEnd (w : Pruned P m t u i j d y) (hr : r<m) : i≤P.p y r :=
  Nat.le_trans w.pathEnd.le (w.mp.row_le (Nat.le_trans w.yj w.jn) (by omega))

theorem upperEnd (w : Pruned P m t u i j d y) (hr : m≤r) : P.p y r<t := by
  rw [w.sameEnd r (by have := w.high;omega)]
  exact P.lt w.pos _

theorem not_escape (w : Pruned P m t u i j d y) (a : Escape P m t u i j d e s) : e≠y := by
  intro g
  subst e
  exact Nat.not_le_of_lt a.small (w.lowerEnd a.low)

end Pruned
end BM.Table
