import BMTwinSlide
/-!
An edge at row t+1 in the final child tree is enough to justify
insertion. The witness may be the controller itself.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

structure Witness (P : Table h) (a t d b : Nat) : Prop where
  pos : 0 < a
  row : 0 < t
  left : a ≤ d
  right : d < b
  endB : b ≤ P.n
  high : P.p b (t+1) = a
  tree : Twig P d
  anc : Chain P 1 P.n a
  mark : P.Marked

structure Away (P : Table h) (a t d b : Nat) : Prop extends Witness P a t d b where
  outside : P.root ≤ a
  limit : P.root = a → P.top ≤ t

namespace Witness

theorem lt (w : Witness P a t d b) : a < P.n := Nat.lt_of_le_of_lt w.left w.tree.pos

theorem hh (w : Witness P a t d b) : t+1 ≤ h :=
  (P.bound (by omega : 0 < t+1) (by rw [w.high];exact Nat.ne_of_gt w.pos :
    P.p b (t+1) ≠ 0)).2.1

theorem topB (w : Witness P a t d b) (e : b = P.n) : t+1 ≤ P.top := by
  by_cases hi : P.top < t+1
  · have f := w.high
    rw [e,top_zero hi] at f
    have := w.pos
    omega
  omega

theorem live (w : Witness P a t d b) : P.Live := by
  by_cases e : b = P.n
  · unfold Live; have := w.topB e;omega
  have := w.endB
  have := w.right
  have l := (w.tree.path.next (by omega)).le
  by_cases hl : P.Live
  · exact hl
  rw [inert_last hl (by omega : 0 < 1)] at l
  omega

theorem raised (w : Witness P a t d b) (f : Slide P U u v m)
    (hu : u ≤ a) (mu : U.Marked) : Witness U (a+v) t (d+v) (b+v) := by
  have := w.left
  have := w.right
  have := w.endB
  have := f.len
  have anc := f.emb.path (Nat.le_refl _) w.anc
  rw [move_ge (by omega : u ≤ P.n),move_ge hu,←f.len] at anc
  refine ⟨by have := w.pos;omega,w.row,by omega,by omega,by omega,?_,⟨by omega,?_⟩,anc,mu⟩
  · rw [f.copy (by omega : u < b) w.endB,w.high,move_ge hu]
  have c := f.emb.path (Nat.le_refl _) w.tree.path
  rw [move_ge (by omega : u ≤ P.n),move_ge (by omega : u ≤ d+1),
    show d+1+v=d+v+1 by omega,←f.len] at c
  exact c

end Witness

namespace Away

theorem above (w : Away P a t d b) (e : b = P.n) : t+1 < P.top := by
  have u := w.topB e
  rcases Nat.eq_or_lt_of_le u with he|he
  · have eq := w.high
    rw [e,he,←w.live.root_eq] at eq
    have := w.limit eq
    omega
  exact he

theorem highCut (w : Away P a t d b) : 1 < P.top := by
  by_cases e : b = P.n
  · have := w.above e;omega
  have := w.endB
  have := w.right
  have l := (w.tree.path.next (by omega)).le
  have h1 : 0 < P.top := w.live
  by_cases le : P.top = 1
  · rw [←le,←w.live.root_eq] at l
    have := w.outside
    have := w.left
    omega
  omega

theorem raised (w : Away P a t d b) (k : Nat) :
    Away (P.pump k) (a+k*P.w) t (d+k*P.w) (b+k*P.w) := by
  have ha := w.outside
  have h := w.live
  have mv := w.mark.pump h k
  have h1 := w.left
  have h2 := w.right
  have h3 := w.endB
  have h4 := h.pump_n k
  have h5 := h.pump_root k
  have h6 := h.pump_top k
  have anc := w.anc.pump_move (Nat.le_refl _) w.mark h k
  rw [move_ge (Nat.le_of_lt h.lt),move_ge ha,←h4] at anc
  refine ⟨⟨by have := w.pos;omega,w.row,by omega,by omega,by omega,?_,⟨by omega,?_⟩,anc,mv⟩,
    by omega,fun eq => by have := w.limit (by omega);omega⟩
  · rw [h.pump_copy (by omega : P.root < b) w.endB,w.high,move_ge ha]
  have c := w.tree.path.pump_move (Nat.le_refl _) w.mark h k
  rw [move_ge (Nat.le_of_lt h.lt),move_ge (by omega : P.root ≤ d+1),
    show d+1+k*P.w=d+k*P.w+1 by omega,←h4] at c
  exact c

end Away
end BM.Table
