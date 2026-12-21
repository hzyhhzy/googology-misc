import ParenVacant
import BMCapOutside
/-!
A copy in an earlier block is fenced up through the next wall.
If its controller is exceptional, in the first new block a path
goes back through this controller. This supplies the extra edge
needed in Clone.retire.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {U V : Table h}

theorem Span.same (w : Span P d m) (hi : m ≤ Q.n)
    (eq : ∀ i, i ≤ m → Q.p i 1 = P.p i 1) : Span Q d m := by
  refine ⟨w.lt,hi,?_⟩
  intro i lo up
  obtain ⟨j,jl,ju,pl,pu⟩ := w.cross lo up
  exact ⟨j,jl,ju,by rw [eq _ ju];exact pl,by rw [eq _ ju];exact pu⟩

theorem OuterPin.first_turn (w : OuterPin P a t d b) :
    Span P.turn d P.n ∧ P.turn.p b (t+1) = a := by
  have e : ∀ i, i ≤ P.n → P.turn.p i 1 = P.p i 1 := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with he|he
    · rw [he,w.live.turn_seam,seam,if_pos w.highCut]
    exact turn_old he _
  refine ⟨w.tree.same (by rw [turn_n];omega) e,?_⟩
  rcases Nat.eq_or_lt_of_le w.endB with h|h
  · have eq := w.high
    rw [h] at eq ⊢
    rw [w.live.turn_seam,seam,if_pos (w.above h),eq]
  rw [turn_old h,w.high]

theorem OuterPin.next_path (w : OuterPin P a t d b)
    (next : Twin P.turn V (a+P.w) t) (anc : Chain P 1 P.n a) :
    Chain V 1 (a+P.w+1) P.n := by
  have u := w.outside
  have h1 : Chain P 1 P.n P.root := .step (w.live.root_chain w.mark w.live)
  have z := (w.live.slide w.mark).emb.path
    (Nat.le_of_lt w.lt) (h1.squeeze anc u)
  rw [move_ge u,move_self,w.live.root_w] at z
  apply Chain.step
  rw [next.tip 1 (by omega),if_pos (show 1 ≤ t from w.row)]
  exact z.same (fun _ _ h => next.old h _)


theorem OuterPin.before (w : OuterPin P a t d b) {r : Nat} (hr : P.top ≤ r) :
    P.turn.p P.n r < a := by
  rw [w.live.turn_seam,seam,if_neg (Nat.not_lt_of_ge hr)]
  exact Nat.lt_of_lt_of_le (P.lt w.live.pos _) w.outside

theorem OuterPin.retire (w : OuterPin P a t d b)
    (next : Twin P.turn V (a+P.w) t) (old : Clone V U a t) (k : Nat) :
    Fenced (V.tower (a+P.w+1) (t+1) k) (U.tower (a+P.w+1+1) (t+1) k) := by
  have hl := w.live
  have hv := next.live hl.turn
  have top : V.top = P.top := next.tops.trans hl.turn_top
  have cut : V.root = P.n := (w.next.roots next).trans hl.turn_root
  have he := next.len
  rw [turn_n] at he
  have mv := next.marked w.next.mark
  have lt := w.lt
  have root : V.root > a := by omega
  have cu := old.rebase.live hv (old.rebase.last (by have := hv.lt;omega))
  have newroot := old.rebase.root_eq (by have := hv.lt;omega) hv
  rw [move_ge (Nat.le_of_lt root)] at newroot
  have widths : U.w = V.w := by
    have := cu.root_w
    have := hv.root_w
    have l := old.len
    omega
  have lo : P.n ≤ a+P.w := by have := hl.root_w;have := w.outside;omega
  have oldb (r : Nat) (hr : V.top ≤ r) : V.p P.n r < a := by
    rw [next.old lo]
    exact w.before (by omega)
  have off := next.vacant (hl.vacant w.outside) lo (by
    intro e r hr
    have := w.limit (by have := hl.root_w;omega)
    exact .inl (w.before (by omega)))
  have hcut : P.n < V.n := by rw [←cut];exact hv.lt
  let x := a+P.w+1+k*V.w
  have u : a+P.w+1 ≤ x := by unfold x;omega
  have up : x ≤ (V.pump k).n := by unfold x;rw [hv.pump_n];omega
  have eq (i : Nat) (hi : i ≤ P.n) (r : Nat) :
      ((V.pump k).cap x (t+1)).p i r = P.turn.p i r := by
    rw [cap_old (by omega : i ≤ x) up,pump_old (by omega : i < V.n),
      next.old (by omega : i ≤ a+P.w)]
  have nb := w.endB
  unfold tower
  rw [widths,show a+P.w+1+1+k*V.w=x+1 by unfold x;omega]
  apply ((old.pump hv root k).cap (by omega : a ≤ x) up w.hh).retire
    (pulse_marked_at (mv.pump hv k) up w.hh) w.left w.right nb w.row
    ((eq b nb _).trans w.first_turn.2)
    (w.first_turn.1.same (by rw [cap_n up];omega) (fun i hi => eq i hi _))
    ((off.pump hv cut.symm oldb k).cap w.pos (by omega) up w.hh)
  intro ex
  obtain ⟨r,hr,_,e⟩ := take_except ex (by rw [cap_n up];omega) w.pos
  rw [eq _ (Nat.le_refl _)] at e
  have ht : r < P.top := by
    by_cases gt : P.top ≤ r
    · have := w.before gt;omega
    omega
  rw [hl.turn_seam,seam,if_pos ht] at e
  have anc := w.mark.first (Nat.le_refl _) hr
  rw [e] at anc
  refine ⟨a+P.w+1,by omega,by rw [cap_n up];omega,(w.next_path next anc).same ?_⟩
  intro i _ hi
  rw [cap_old (by omega : i ≤ x) up,pump_old (by omega : i < V.n)]

variable [R : Rank h]

theorem OuterPin.cap_below (w : OuterPin P a t d b) : P.cap a (t+1) ≺ʳ P := by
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

theorem OuterPin.tower_below (w : OuterPin P a t d b) (k : Nat) : P.tower a (t+1) k ≺ʳ P :=
  (w.raised k).cap_below.thenWeak (w.live.pump_eq k).1

end BM.Table
