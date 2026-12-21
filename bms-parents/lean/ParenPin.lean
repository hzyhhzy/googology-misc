import ParenWall
import ParenPulse
/-!
An incoming reference at row t+1 can be isolated across a
connected interval. Its final column need not descend from a.
In particular a later root before a may skip a altogether.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {U V : Table h}

structure Pin (P : Table h) (a t d b : Nat) : Prop where
  pos : 0 < a
  row : 0 < t
  left : a ≤ d
  right : d < b
  endB : b ≤ P.n
  high : P.p b (t+1) = a
  tree : Span P d P.n
  mark : P.Marked

structure OuterPin (P : Table h) (a t d b : Nat) : Prop extends Pin P a t d b where
  outside : P.root ≤ a
  limit : P.root = a → P.top ≤ t

namespace Pin

theorem lt (w : Pin P a t d b) : a < P.n := Nat.lt_of_le_of_lt w.left w.tree.lt

theorem hh (w : Pin P a t d b) : t+1 ≤ h :=
  (P.bound (by omega : 0 < t+1) (by rw [w.high];exact Nat.ne_of_gt w.pos :
    P.p b (t+1) ≠ 0)).2.1

theorem topB (w : Pin P a t d b) (e : b = P.n) : t+1 ≤ P.top := by
  by_cases hi : P.top < t+1
  · have f := w.high
    rw [e,top_zero hi] at f
    have := w.pos
    omega
  omega

theorem live (w : Pin P a t d b) : P.Live := by
  by_cases e : b = P.n
  · unfold Live; have := w.topB e;omega
  have := w.endB
  have := w.right
  have l := w.tree.last (by omega)
  by_cases hl : P.Live
  · exact hl
  rw [inert_last hl (by omega : 0 < 1)] at l
  omega

theorem raised (w : Pin P a t d b) (f : Slide P U u v m)
    (hu : u ≤ a) (mu : U.Marked) : Pin U (a+v) t (d+v) (b+v) := by
  have := w.left
  have := w.right
  have := w.endB
  have := f.len
  have endn : a < P.n := w.lt
  have tr := w.tree.map f.emb (b := d+v) (by rw [move_ge (by omega : u ≤ d+1)];omega)
  rw [move_ge (by omega : u ≤ P.n),←f.len] at tr
  refine ⟨by have := w.pos; omega,w.row,by omega,by omega,by omega,?_,tr,mu⟩
  rw [f.copy (by omega : u < b) w.endB,w.high,move_ge hu]

end Pin

namespace OuterPin

theorem above (w : OuterPin P a t d b) (e : b = P.n) : t+1 < P.top := by
  have u := w.topB e
  rcases Nat.eq_or_lt_of_le u with he|he
  · have eq := w.high
    rw [e,he,←w.live.root_eq] at eq
    have := w.limit eq
    omega
  exact he

theorem highCut (w : OuterPin P a t d b) : 1 < P.top := by
  by_cases e : b = P.n
  · have := w.above e;omega
  have := w.endB
  have := w.right
  have l := w.tree.last (by omega)
  have h1 : 0 < P.top := w.live
  by_cases le : P.top = 1
  · rw [←le,←w.live.root_eq] at l
    have := w.outside
    have := w.left
    omega
  omega

theorem raised (w : OuterPin P a t d b) (k : Nat) :
    OuterPin (P.pump k) (a+k*P.w) t (d+k*P.w) (b+k*P.w) := by
  have ha := w.outside
  have h := w.live
  have mv := w.mark.pump h k
  have h1 := w.left
  have h2 := w.right
  have h3 := w.endB
  have h4 := h.pump_n k
  have h5 := h.pump_root k
  have h6 := h.pump_top k
  have xx : Slide P (P.pump k) P.root (k*P.w) P.top := by
    refine ⟨h.pos,Nat.le_of_lt h.lt,h4,?_,?_,?_,?_⟩
    · intro i r e
      exact Table.pump_old (by have := h.lt;omega) _ _
    · intro r hr
      exact h.pump_head k r hr
    · intro r hr
      exact h.pump_ret w.mark hr k
    intro i hi hi' r
    exact h.pump_copy hi hi' k r
  exact ⟨w.toPin.raised xx ha mv,by omega,fun eq => by have := w.limit (by omega);omega⟩

end OuterPin
theorem OuterPin.roots (w : OuterPin P a t d b) (c : Twin P Q a t) : Q.root = P.root :=
  c.regular w.live w.outside w.limit

theorem OuterPin.width (w : OuterPin P a t d b) (c : Twin P Q a t) : Q.w = P.w+1 := by
  have := w.roots c
  have := c.len
  have := (c.live w.live).root_w
  have := w.live.root_w
  omega

theorem OuterPin.hybrid (w : OuterPin P a t d b) (c : Twin P Q a t) :
    ∃ V, Twin P.turn V (a+P.w) t ∧ Clone V Q.turn a t ∧
      V.take P.n = P.turn.take P.n := by
  have hl := w.live
  have hq := c.live hl
  have root := w.roots c
  have hu := w.outside
  have lim := w.limit
  have cut := hl.root_w
  have len := c.len
  have le := c.lt
  have width := w.width c
  have ps := hl.slide w.mark
  obtain ⟨V,qs,same⟩ := ps.lift hu (Nat.le_of_lt le) (by omega : a ≤ Q.n) c.bg
  have hv := qs.len
  have old : ∀ i, i ≤ P.n → ∀ r, V.p i r = P.turn.p i r :=
    fun _ hi => common_initial same (by omega)
  refine ⟨V,c.raised hl ps qs hu (fun e => Nat.le.step (lim e))
    (fun _ hi => common_initial same hi),?_,same_pre same (by omega)⟩
  refine ⟨c.pos,by omega,by rw [turn_n];omega,?_,?_,?_⟩
  · intro i hi r
    rw [old _ (by omega : i ≤ P.n),turn_old (by omega : i < Q.n),
      turn_old (by omega : i < P.n),c.old hi]
  · intro r hr
    rw [old _ (by omega : a ≤ P.n),turn_old le,
      turn_old (by omega : a+1 < Q.n),c.tip r hr]
  intro i hi hi' r hr
  rcases Nat.lt_trichotomy i P.n with l|e|g
  · rw [old _ (by omega : i ≤ P.n),turn_old l,turn_old (by omega : i+1 < Q.n),c.copy hi l r hr]
  · subst i
    rw [old _ (Nat.le_refl _),←len,hq.turn_seam,hl.turn_seam,seam,seam,c.tops,root]
    by_cases e : r < P.top
    · rw [if_pos e,if_pos e,c.low hr e]
    rw [if_neg e,if_neg e,c.old hu,move_lt (Nat.lt_of_lt_of_le (P.lt hl.pos _) hu)]
  let x := i-P.w
  have hx : P.root < x := by unfold x;omega
  have hx' : x ≤ Q.n := by unfold x;omega
  rw [show i+1=x+Q.w by unfold x;omega,show i=x+P.w by unfold x;omega,
    hq.turn_copy (by omega : Q.root < x) hx',qs.copy hx hx',root,width,
    move_bypass hu (by omega : a ≤ P.root+P.w)]

theorem OuterPin.next (w : OuterPin P a t d b) :
    OuterPin P.turn (a+P.w) t (d+P.w) (b+P.w) := by
  have e := w.raised 1
  rw [Nat.one_mul] at e
  exact e

def fenceRule : Rule h := fun P Q a t _ _ g =>
  g = 0 ∧ Twin P Q a t ∧ ∃ d b, Pin P a t d b

theorem fence_lifts : Lifts (fenceRule (h := h)) := by
  intro P Q U V a t p q g u v m _ _ _ _ data safe _ _ lp lq slot mu _
  obtain ⟨rfl,c,d,b,w⟩ := data
  exact ⟨rfl,c.raised_slot w.live lp lq safe slot,_,_,w.raised lp safe.le mu⟩

abbrev Fenced (P Q : Table h) := Guarded (reverseRule fenceRule) Q P

theorem Pin.fenced {p q : Nat} (w : Pin (P.take p) a t d b)
    (c : Twin (P.take p) (Q.take q) a t)
    (slot : Slot P Q a t p q) (mp : P.Marked) : Fenced P Q :=
  (show Guard fenceRule P Q a t p q 0 from
    ⟨slot,mp,slot.flip.marked mp (c.marked w.mark),slot.ge,rfl,c,_,_,w⟩).reverse.guarded

end BM.Table
