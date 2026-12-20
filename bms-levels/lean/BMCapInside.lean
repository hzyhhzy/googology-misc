import BMBridge
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

theorem cap_top (ha : a ≤ P.n) (hp : 0 < a) (hs : s ≤ h) : (P.cap a s).top = s :=
  pulse_top hp (Nat.le_of_eq (Nat.min_eq_left ha).symm) hs

theorem cap_root (ha : a ≤ P.n) (hp : 0 < a) (hs0 : 0 < s) (hs : s ≤ h) :
    (P.cap a s).root = a :=
  pulse_root hp (Nat.le_of_eq (Nat.min_eq_left ha).symm) hs0 hs

theorem cap_twig (hi : i ≤ P.n) (hs : 0 < s) (hs' : s ≤ h)
    (c : Chain P 1 i (d+1)) : Twig (P.cap i s) d := by
  have := c.le
  refine ⟨by rw [cap_n hi];omega,?_⟩
  rw [cap_n hi]
  apply Chain.step
  rw [cap_last hi hs' (by omega : 0 < 1),if_pos (show 1 ≤ s from hs)]
  exact c.same fun _ _ h => cap_old h hi _ _

theorem Away.first_turn (w : Away P a t d b) :
    Chain P.turn 1 P.n (d+1) ∧ P.turn.p b (t+1) = a := by
  have e : ∀ i, i ≤ P.n → P.turn.p i 1 = P.p i 1 := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with he|he
    · rw [he,w.live.turn_seam,seam,if_pos w.highCut]
    exact turn_old he _
  refine ⟨w.tree.path.same (fun _ _ hv => e _ hv),?_⟩
  rcases Nat.eq_or_lt_of_le w.endB with h|h
  · have eq := w.high
    rw [h] at eq ⊢
    rw [w.live.turn_seam,seam,if_pos (w.above h),eq]
  rw [turn_old h,w.high]

theorem Away.next_path (w : Away P a t d b)
    (next : Twin P.turn V (a+P.w) t) :
    Chain V 1 (a+P.w+1) P.n := by
  have u := w.outside
  have h1 : Chain P 1 P.n P.root := .step (w.live.root_chain w.mark w.live)
  have z := (w.live.slide w.mark).emb.path
    (Nat.le_of_lt w.lt) (h1.squeeze w.anc u)
  rw [move_ge u,move_self,w.live.root_w] at z
  apply Chain.step
  rw [next.tip 1 (by omega),if_pos (show 1 ≤ t from w.row)]
  exact z.same (fun _ _ h => next.old h _)

theorem Live.later_path (hl : V.Live) (mv : V.Marked) (hr : 1 < V.top)
    (hx : x < V.n) (anc : Chain V 1 x V.root)
    (old : Chain V 1 V.root (d+1)) (k : Nat) :
    Chain (V.pump k) 1 (x+k*V.w) (d+1) := by
  have z := anc.pump_move (Nat.le_of_lt hx) mv hl k
  rw [move_ge anc.le,move_self] at z
  apply z.trans
  apply (hl.pump_ret mv hr k).trans
  exact old.same (fun _ _ h => Table.pump_old (Nat.lt_of_le_of_lt h hl.lt) _ _)

variable [R : Rank h]

theorem Clone.pulse_inner (c : Clone V U a t) (hl : V.Live) (mv : V.Marked)
    (hr : 1 < V.top) (ha : a < V.root) (had : a ≤ d) (hb : d < b) (hb' : b ≤ V.root)
    (high : V.p b (t+1) = a) (hh : t+1 ≤ h)
    (hx : x < V.n) (anc : Chain V 1 x V.root) (old : Chain V 1 V.root (d+1)) (k : Nat) :
    (U.pump k).cap (x+k*V.w+1) (t+1) ≼ʳ (V.pump k).cap (x+k*V.w) (t+1) := by
  have hle := anc.le
  have hpos : 0 < x+k*V.w := by omega
  have hi : x+k*V.w ≤ (V.pump k).n := by rw [hl.pump_n];omega
  have base := (c.pump hl ha k).cap (by omega : a ≤ x+k*V.w) hi hh
  have twig := cap_twig hi (by omega : 0 < t+1) hh (hl.later_path mv hr hx anc old k)
  have mark := pulse_marked_at (mv.pump hl k) hi hh
  have rt := cap_root hi hpos (by omega : 0 < t+1) hh
  have live : ((V.pump k).cap (x+k*V.w) (t+1)).Live := by
    unfold Live;rw [cap_top hi hpos hh];omega
  apply base.interior mark live (by rw [rt];omega) twig had hb (by rw [cap_n hi];omega)
    (Nat.lt_succ_self _) hh
  rw [cap_old (by omega : b ≤ x+k*V.w) hi,pump_old (Nat.lt_of_le_of_lt hb' hl.lt),high]

end BM.Table
