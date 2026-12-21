import ParenFoldHigh
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Marked.bud (mp : P.Marked) (ha : a≤P.n) (hm : m≤h) :
    (P.bud a m).Marked := by
  intro i hi r
  rw [bud_n] at hi
  by_cases e : i≤P.n
  · have v := P.bud_pre a m
    rw [←v.eq e,←v.eq e]
    exact (mp i e r).pre v (Nat.le_trans (P.le _ _) e)
  rw [show i=P.n+1 by omega]
  by_cases b : r=0
  · subst r;apply Chain.base
    rw [bud_at ha hm (by omega : 0<0+1)]
    simp;split <;> omega
  rw [bud_at ha hm (by omega : 0<r),bud_at ha hm (by omega : 0<r+1)]
  by_cases u : r+1≤m
  · rw [if_pos u,if_pos (by omega : r≤m)];exact .refl _
  rw [if_neg u];exact .zero _ _ _

/-- A complete extra copy of a final interval, denoted by μ in the notes. -/
def fullCopy (P : Table h) (a m k : Nat) := (P.bud a m).expand k

structure CopyAt (P : Table h) (a m : Nat) : Prop where
  mp : P.Marked
  pos : 0<a
  le : a≤P.n
  row : 0<m
  hh : m≤h

namespace CopyAt
variable (w : CopyAt P a m)
include w
theorem marked : (P.bud a m).Marked := w.mp.bud w.le w.hh
theorem top : (P.bud a m).top=m := bud_ctrl w.le w.pos w.row w.hh
theorem live : (P.bud a m).Live := by unfold Live;rw [w.top];exact w.row
theorem root : (P.bud a m).root=a := bud_root w.le w.pos w.row w.hh
theorem width : (P.bud a m).w=P.n+1-a := by rw [Table.w,bud_n,w.root]
theorem size : (P.fullCopy a m k).n=P.n+k*(P.n+1-a) := by
  rw [fullCopy,w.live.expand_n,bud_n,w.width,Nat.add_sub_cancel]
theorem mark : (P.fullCopy a m k).Marked := w.marked.expand k
theorem pre : Pre P (P.fullCopy a m k) := by
  have v := (P.bud a m).expand_pre (Nat.zero_le k)
  rw [expand_zero,bud_drop] at v;exact ⟨by rw [w.size];omega,v.eq⟩

theorem slide (k : Nat) : Slide P (P.fullCopy a m k) a (k*(P.n+1-a)) m := by
  have v := w.live.slide_pump w.marked k
  have e := v.cut (by rw [w.root];exact w.le : (P.bud a m).root≤P.n)
    (P.bud_pre a m).le
  rw [(P.bud_pre a m).take_eq,w.root,w.top,w.width] at e
  rw [fullCopy,w.live.expand,drop,w.live.pump_n,bud_n,w.width,
    show P.n+1+k*(P.n+1-a)-1=P.n+k*(P.n+1-a) by omega]
  exact e

theorem one : Slide P (P.fullCopy a m 1) a (P.n+1-a) m := by
  have e := w.slide 1;rw [Nat.one_mul] at e;exact e

theorem first (hr : 0<r) (lo : r<m) :
    (P.fullCopy a m 1).p (P.n+1) r=a := by
  unfold fullCopy
  have e := w.live.expand_seam (Nat.lt_succ_self 0) r
  rw [seam,w.top,if_pos lo,bud_n,bud_at w.le w.hh hr,if_pos (Nat.le_of_lt lo)] at e
  exact e
end CopyAt

end BM.Table
