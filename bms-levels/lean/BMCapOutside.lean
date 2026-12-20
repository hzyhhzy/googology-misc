import BMCapInside
/-!
Restore earlier anchor images from right to left. A final high witness
makes each earlier comparison an interior one. The very last instance
is handled by the high-control case.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

def tower (P : Table h) (a s k : Nat) := (P.pump k).cap (a+k*P.w) s

@[simp] theorem tower_zero (P : Table h) (a s : Nat) : P.tower a s 0 = P.cap a s := by
  simp [tower]

theorem Live.tower_succ (hl : P.Live) (a s k : Nat) :
    P.tower a s (k+1) = P.turn.tower (a+P.w) s k := by
  unfold tower
  rw [show k+1=1+k by omega,pump_add,Nat.add_mul,Nat.one_mul,hl.turn_w,←Nat.add_assoc]
  rfl

theorem Live.tower_pre (hl : P.Live) (ha : P.root ≤ a) (s k : Nat) :
    Pre (P.expand k) (P.tower a s (k+1)) := by
  have hk := hl.pump k
  have d : Pre (P.pump k).drop (P.pump (k+1)) := by
    rw [pump_succ]
    refine ⟨by rw [drop_n,turn_n];omega,?_⟩
    intro i hi r
    rw [drop_n] at hi
    have := hk.npos
    rw [drop_p (by omega : i < (P.pump k).n),turn_old (by omega : i < (P.pump k).n)]
  rw [hl.expand]
  apply Pre.trans (B := (P.pump (k+1)).take (a+(k+1)*P.w)) _ (pulse_pre _ _ _)
  have e : (P.pump k).drop.n ≤ a+(k+1)*P.w := by
    rw [drop_n,hl.pump_n,Nat.succ_mul]
    have := hl.root_w
    omega
  refine ⟨by rw [take_n];have := d.le;omega,?_⟩
  intro i hi r
  rw [(P.pump (k+1)).take_p (Nat.le_trans hi e),d.eq hi]

theorem Away.next (w : Away P a t d b) :
    Away P.turn (a+P.w) t (d+P.w) (b+P.w) := by
  have e := w.raised 1
  rw [Nat.one_mul] at e
  exact e

variable [R : Rank h]

theorem Away.cap_below (w : Away P a t d b) : P.cap a (t+1) ≺ʳ P := by
  have hl := w.live
  have ha := w.lt
  have hw := hl.wpos
  have e : Pre (P.take a) P.turn.drop := by
    refine ⟨by rw [take_n,drop_n,turn_n];omega,?_⟩
    intro i hi r
    rw [take_n] at hi
    rw [P.take_p (by omega : i ≤ a),drop_p (by rw [turn_n];omega : i < P.turn.n),
      turn_old (by omega : i < P.n)]
  have top : b < P.turn.n := by rw [turn_n];have := w.endB;omega
  have act : P.turn.drop.p b (t+1) = a := by rw [drop_p top,w.first_turn.2]
  have mt := w.mark.turn hl
  obtain ⟨_,c⟩ := pulse_projection e (mt.take _) (by rw [take_n];omega : a ≤ (P.take a).n)
    w.hh (by have := w.left;have := w.right;rw [take_n];omega : (P.take a).n < b)
      (by rw [drop_n];omega) act
  exact (c.rank (mt.take _)).thenBelow ((drop_step hl.turn.npos).below.thenWeak hl.turn_eq.1)

theorem Away.tower_below (w : Away P a t d b) (k : Nat) : P.tower a (t+1) k ≺ʳ P :=
  (w.raised k).cap_below.thenWeak (w.live.pump_eq k).1

theorem Away.compare_old (w : Away P a t d b) (c : Twin P Q a t)
    (next : Twin P.turn V (a+P.w) t) (old : Clone V Q.turn a t)
    (same : V.take P.n = P.turn.take P.n) (k : Nat) :
    Q.turn.tower (a+1+Q.w) (t+1) k ≼ʳ V.tower (a+P.w+1) (t+1) k := by
  have hl := w.live
  have hv := next.live hl.turn
  have top : V.top = P.top := next.tops.trans hl.turn_top
  have cut : V.root = P.n := (w.next.roots next).trans hl.turn_root
  have he := next.len
  rw [turn_n] at he
  have width := w.width c
  have mv := next.marked w.next.mark
  have lt := w.lt
  have root : V.root > a := by omega
  have cu := old.rebase.live hv (old.rebase.last (by have := hv.lt;omega))
  have newroot := old.rebase.root_eq (by have := hv.lt;omega) hv
  rw [move_ge (Nat.le_of_lt root)] at newroot
  have widths : Q.turn.w = V.w := by
    have := cu.root_w
    have := hv.root_w
    have l := old.len
    omega
  have nb := w.endB
  have hi : V.p b (t+1) = a := (common_initial same nb _).trans w.first_turn.2
  have back : Chain V 1 V.root (d+1) := by
    rw [cut]
    exact w.first_turn.1.same fun _ _ hu => common_initial same hu _
  have base := w.next_path next
  rw [←cut] at base
  unfold tower
  rw [widths,show a+1+Q.w+k*V.w=a+P.w+1+k*V.w+1 by omega]
  exact old.pulse_inner hv mv (by rw [top];exact w.highCut) root w.left w.right (by omega) hi
    w.hh (by omega) base back k

theorem Away.tower (w : Away P a t d b) (c : Twin P Q a t) (k : Nat) :
    Q.tower (a+1) (t+1) k ≼ʳ P.tower a (t+1) k := by
  induction k generalizing P Q a d b with
  | zero =>
    rw [tower_zero,tower_zero]
    have e := c.bottom.cap_high (w.mark.take _) (Nat.lt_succ_self t) w.hh
    have hp := w.lt
    have hn := c.len
    unfold Table.cap at e ⊢
    rw [take_drop (by omega : a+1 < Q.n),take_drop hp] at e
    exact e
  | succ k ih =>
    obtain ⟨V,next,old,same⟩ := w.hybrid c
    rw [w.live.tower_succ,(c.live w.live).tower_succ]
    exact (w.compare_old c next old same k).trans (ih w.next next)

theorem Away.upper (w : Away P a t d b) (c : Twin P Q a t) : Q ≼ʳ P := by
  apply Weak.of_terms
  intro k _
  have left := (c.live w.live).tower_pre (by rw [w.roots c];have := w.outside;omega :
      Q.root ≤ a+1) (t+1) k
  exact left.desc.weak.thenBelow ((w.tower c (k+1)).thenBelow (w.tower_below _))

end BM.Table
