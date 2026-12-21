import ParenEscape
/-!
Local problems. Use the full weak table as background except
at the first station where its drop suffices.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def offset (P : Table h) (u i d : Nat) := if i=u then P.n-d else P.n+1-d

def bough (P : Table h) (u i d j : Nat) :=
  P.graft d j (P.offset u i d) i (h+1)

def mounted (P : Table h) (m u i d j : Nat) :=
  (P.bough u i d j).capAt (j+P.offset u i d) m i

namespace Leg

theorem startAt (w : Leg P m t u i j d) :
    d+P.offset u i d=if i=u then P.n else P.n+1 := by
  have := w.dn;unfold offset;split <;> omega

theorem graft (w : Leg P m t u i j d) :
    Graft P i d j (P.offset u i d) i m (h+1) := by
  have l := w.arm.gt
  have h := w.high
  have a := w.height
  have f := w.startAt
  have n := w.jn
  have e := w.dj
  refine ⟨w.good,w.ip,Nat.le_refl _,l,e,n,by split at f <;> omega,
    by split at f <;> omega,h,by omega,?_,.refl _,.inl (.refl _),w.arm.edge,
    fun _ dx xj => w.tree dx (Nat.le_trans xj n),?_,
    fun _ _ dx xj hr _ => .inl (w.safe dx (Nat.le_trans xj n) hr)⟩
  · exact w.ord.forest (Nat.le_refl _) w.arm.ancestor (by split at f <;> omega)
      (by split at f <;> omega)
  intro x r dx xj hr _ eq
  rcases Nat.eq_or_lt_of_le xj with g|g
  · subst x
    apply Nat.le_of_not_gt;intro gt
    have le := w.mp.row_le n (Nat.le_of_lt gt)
    have := w.dst.2.2;have := w.ui;omega
  exact w.ceiling dx g hr eq

theorem bloom (w : Leg P m t u i j d) (gt : u<i) :
    Bloom (P.bough u i d j) (d+P.offset u i d) i m (j+P.offset u i d) :=
  w.graft.bloom w.height (by omega) w.rejoin (w.middle gt)

theorem read (w : Leg P m t u i j d) (dx : d≤x) (xj : x≤j) (hr : 0<r) :
    (P.bough u i d j).p (x+P.offset u i d) r=squash i d (P.offset u i d) (P.p x r) := by
  by_cases rh : r≤h
  · exact w.graft.cell dx xj hr (by omega)
  rw [above _ (by omega : h<r),above _ (by omega : h<r),
    squash_lt w.arm.gt w.ip]

theorem near (w : Leg P m t u i j d) (dx : d≤x) (xj : x≤j)
    (c : Chain P m (P.p x (m-1)) i) :
    Chain (P.bough u i d j) m ((P.bough u i d j).p (x+P.offset u i d) (m-1)) i := by
  have l : 0<m-1 := by have := w.high;omega
  have q := w.graft.forward w.row c
    (Nat.lt_of_lt_of_le (P.lt (by have := w.graft.dp;omega) _) xj)
    (w.safe dx (Nat.le_trans xj w.jn) l) (.inr (.inl rfl)) (by omega)
  rw [squash_mid (Nat.le_refl _) w.arm.gt] at q
  rw [w.read dx xj l];exact q

theorem crown (w : Leg P m t u i j d) :
    Crown (P.bough u i d j) (j+P.offset u i d) m i := by
  have c := w.near w.dj (Nat.le_refl _) w.rejoin
  have g : (P.bough u i d j).Ordinary := w.graft.ordinary
  refine ⟨g.marked,w.ip,by have := w.lt;omega,Nat.le_refl _,w.row,w.height,.step ?_⟩
  exact g.marked.mono (le _ (j+P.offset u i d) _) c (Nat.sub_le _ _)

theorem mountedMark (w : Leg P m t u i j d) : (P.mounted m u i d j).Marked :=
  w.crown.mark

end Leg
end BM.Table
