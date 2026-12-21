import ParenCopyChart
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

def prolong (P : Table h) (m t u d z s : Nat) (A : Table h) :=
  (P.actualTree m t u d z s).stitch A (P.n-1)

namespace Piece
variable [R : Rank h]
variable (w : Piece P m t u i P.n d y z s)
include w

theorem endSlot :
    Slot (P.prolong m t u d z s (P.capAt P.n m u)) (P.actualTree m t u d z s)
      (P.n-1) h P.n (P.n-1) := by
  have c := w.endCap
  have eq := w.actualOld.trans (c.takeOld (by have := w.length;omega : P.n-1<P.n)).symm
  have r : Detached (P.actualTree m t u d z s) (P.n-1) h (P.n-1) := by
    have v := Detached.after ((P.actualTree m t u d z s).take_pre (P.n-1))
    rw [show ((P.actualTree m t u d z s).take (P.n-1)).n=P.n-1 from
      Nat.min_eq_left (Nat.le_trans (Nat.sub_le _ _) w.trunk.start)] at v
    exact v
  have e := r.slot (by rw [c.n];omega : P.n-1≤(P.capAt P.n m u).n)
    (fun {_ _} h => common_initial eq.symm h.le _)
  rw [c.n] at e;exact e.flip

theorem longMark :
    (P.prolong m t u d z s (P.capAt P.n m u)).Marked := by
  have e := (P.actualTree m t u d z s).stitch_pre (P.capAt P.n m u) (P.n-1)
  have f := e.take_eq
  rw [w.endCap.n] at f
  exact w.endSlot.marked w.trunk.mx (by unfold prolong;rw [f];exact w.endCap.mark)

theorem furnish (ui : u<i) (ua : u≤a) (ai : a≤i)
    (first : u<a → r=1) (hi : u=a → m<r) (cp : CopyAt (P.capAt P.n m u) a r) :
    Portable (P.prolong m t u d z s (P.capAt P.n m u)) ((P.capAt P.n m u).fullCopy a r 1) P.n := by
  have c := w.endCap
  have p := (P.actualTree m t u d z s).stitch_pre (P.capAt P.n m u) (P.n-1)
  have y0 := cp.pre (k:=1)
  have l := p.le
  have r0 := y0.le
  have eq := p.take_eq.trans y0.take_eq.symm
  rw [c.n] at l r0 eq
  refine ⟨w.longMark,cp.mark,l,r0,eq,?_⟩
  intro U V k f x v bg _ mv
  have y : Chart ((P.capAt P.n m u).fullCopy a r 1) V (P.capAt P.n m u).n k f := by
    rw [c.n];exact v
  have src := cp.push ua first y
  rw [c.n] at src
  obtain ⟨Z,e,pre,mz,rk⟩ := w.extract (Nat.le_max_left _ _) (by omega) src mv
  have n : V.n=P.n+(P.n+1-a)+k := by rw [v.len,cp.one.len,c.n]
  have il := w.lt
  have b : Pre (U.take (P.n+k)) Z := by
    rw [bg]
    exact (take_pre_of_le V (by omega : P.n+k≤V.n-1)).trans pre
  have t := w.endSlot.back.comp x.toRebase
  apply Weak.trans _ rk
  refine (w.trunk.detached.cover t b e (by omega) ?_).rank mz
  intro j r hr sm
  have g := cp.ret ua (by rw [c.n];omega) hi y hr sm
  rw [c.n] at g
  rw [Function.comp_apply (f:=f) (g:=move (P.n-1+1) (P.n-(P.n-1))),move_lt
    (by have := sm.le;omega : j<P.n-1+1)]
  have le := src.old (Nat.le_trans sm.le (Nat.le_max_left u (a-1)))
  exact g.pre pre (by rw [drop_n];omega)
end Piece

end BM.Table
