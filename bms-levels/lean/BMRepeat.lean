import BMInsert
/-!
An active prefix of a first-row subtree may be repeated. Only edges
of the short prefix and the next first-row edge are inspected.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

structure Repeat (P Q : Table h) (a p : Nat) : Prop extends Slot P Q a h p a where
  markQ : Q.Marked
  lenpos : a < p
  active : p < Q.n
  equal : P.take p = Q.take p
  entered : Chain Q 1 (p+1) (a+1)

def Reg (Q : Table h) (a p : Nat) :=
  p+1 < Q.n ∨ Q.top ≠ 1 ∨ Q.root ≠ a+1

def Stable (P Q : Table h) := ∃ a p, P.Repeat Q a p ∧ Q.Reg a p

namespace Repeat

theorem markP (w : P.Repeat Q a p) : P.Marked :=
  w.toSlot.marked w.markQ (by rw [w.equal]; exact w.markQ.take _)

theorem nt (w : P.Repeat Q a p) : a < Q.n := Nat.lt_trans w.lenpos w.active

theorem probe (w : P.Repeat Q a p) (hl : Q.Live) (e : Q.Reg a p)
    (he : p+1 = Q.n)  : Chain Q 1 (Q.seam 1) (a+1) := by
  have u := w.entered.next (by have := w.lenpos;omega)
  rw [he] at u
  by_cases hm : 1 < Q.top
  · rw [seam,if_pos hm]
    exact u
  have h1 : Q.top = 1 := by have h : 0 < Q.top := hl;omega
  rw [seam,if_neg hm]
  have eq := hl.root_eq
  rw [h1] at eq
  have := hl.lt
  unfold Reg at e
  rw [←eq] at u
  exact u.next (by omega)

theorem exceptional (w : P.Repeat Q a p) (e : ¬Q.Reg a p) : P = Q.turn := by
  have hp := w.lenpos
  have hn := w.active
  have hsize := w.size
  unfold Reg at e
  have h1 : Q.top = 1 := by omega
  have hr : Q.root = a+1 := by omega
  have hl : Q.Live := by unfold Live;omega
  have hw := hl.root_w
  have hwp : p-a = Q.w := by omega
  apply Table.ext (by rw [turn_n];omega)
  intro i _ hi r hr' _
  by_cases old : i ≤ p
  · rw [turn_old (by omega : i < Q.n),common_initial w.equal old]
  let x := i-Q.w
  have hx : a < x := by unfold x;omega
  have hxe : x ≤ Q.n := by unfold x;omega
  rw [show i = x+(p-a) by unfold x;omega,w.off hx hxe hr',hwp,←hr]
  rcases Nat.eq_or_lt_of_le (show Q.root ≤ x by omega) with h|h
  · rw [←h,hw,hl.turn_seam,seam,if_neg (by omega : ¬r < Q.top),move_lt (Q.lt hl.pos _)]
  exact (hl.turn_copy h hxe _).symm

theorem renewed (w : P.Repeat Q a p) (hl : Q.Live) (e : Q.Reg a p)
    (slot : Slot U V a h p a) (mv : V.Marked)
    (hu : U.take p = P.take p) (hv : V.take p = Q.take p) (hv' : Q.n ≤ V.n)
    (before : ∀ i, i < Q.n → V.p i 1 = Q.p i 1)
    (probe' : V.p Q.n 1 = Q.seam 1) : U.Repeat V a p := by
  have ht := w.active
  refine ⟨slot,mv,w.lenpos,by omega,hu.trans (w.equal.trans hv.symm),?_⟩
  by_cases hp : p+1 = Q.n
  · rw [hp]
    apply Chain.step
    rw [probe']
    have bound : Q.seam 1 < Q.n := by
      unfold Table.seam
      split
      · exact Q.lt hl.npos _
      exact Nat.lt_trans (Q.lt hl.pos _) hl.lt
    exact (w.probe hl e hp).same fun _ _ hi => before _ (Nat.lt_of_le_of_lt hi bound)
  exact w.entered.same fun _ _ hi => before _ (by omega)

end Repeat
end BM.Table
