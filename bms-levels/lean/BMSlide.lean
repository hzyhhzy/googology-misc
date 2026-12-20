import BMInner
/-!
Moving an edited prefix across a common cut. The old initial part
stays put. The image of the cut inherits its high rows, and the low
rows have paths back to the old cut.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V : Table h}

structure Slide (P Q : Table h) (u d m : Nat) : Prop where
  pos : 0 < u
  le : u ≤ P.n
  len : Q.n = P.n+d
  old : ∀ {i r}, i < u ∨ i = u ∧ r < m → Q.p i r = P.p i r
  high : ∀ {r}, m ≤ r → Q.p (u+d) r = P.p u r
  low : ∀ {r}, r < m → Chain Q r (u+d) u
  copy : ∀ {i}, u < i → i ≤ P.n → ∀ r, Q.p (i+d) r = move u d (P.p i r)

namespace Slide

theorem cut (w : Slide P Q u d m) (ha : u ≤ a) (hb : a ≤ P.n) :
    Slide (P.take a) (Q.take (a+d)) u d m := by
  have := w.len
  refine ⟨w.pos,by rw [take_n];omega,by rw [take_n,take_n];omega,?_,?_,?_,?_⟩
  · intro i r e
    rw [P.take_p (by omega : i ≤ a),Q.take_p (by omega : i ≤ a+d),w.old e]
  · intro r hr
    rw [Q.take_p (by omega : u+d ≤ a+d),P.take_p ha,w.high hr]
  · intro r hr
    exact (w.low hr).cut (Q.take_pre _) (by rw [take_n];omega)
  intro i hi hi' r
  rw [take_n] at hi'
  rw [Q.take_p (by omega : i+d ≤ a+d),P.take_p (by omega : i ≤ a),w.copy hi (by omega)]

theorem emb (w : Slide P Q u d m) : Emb P Q (move u d) := by
  refine ⟨move_lt w.pos _,by rw [w.len,move_ge w.le];omega,
    fun hij _ => move_mono hij,?_⟩
  intro i hi r _
  rcases Nat.lt_trichotomy i u with he|he|he
  · rw [move_lt he,move_lt (Nat.lt_of_le_of_lt (P.le _ _) he),← w.old (.inl he)]
    exact .one _ _ _
  · subst i
    rw [move_self,move_lt (P.lt w.pos _)]
    by_cases hr : r < m
    · rw [← w.old (r := r) (.inr ⟨rfl,hr⟩)]
      exact (w.low hr).trans (.one _ _ _)
    rw [← w.high (by omega : m ≤ r)]
    exact .one _ _ _
  rw [move_ge (Nat.le_of_lt he),← w.copy he hi]
  exact .one _ _ _

theorem marked (w : Slide P Q u d m) (hp : P.Marked)
    (pre : ∀ i, i ≤ u+d → ∀ r, Chain Q r (Q.p i r) (Q.p i (r+1))) :
    Q.Marked := by
  intro x hx r
  by_cases e : x ≤ u+d
  · exact pre x e _
  have := w.len
  let i := x-d
  have hi : i ≤ P.n := by unfold i; omega
  have hu : u < i := by unfold i;omega
  rw [show x=i+d by unfold i;omega,w.copy hu hi,w.copy hu hi]
  exact w.emb.path (Nat.le_trans (P.le _ _) hi) (hp i hi _)

theorem head (w : Slide P Q u d m) (hp : P.Marked) (hr : m ≤ r) :
    Chain Q r (Q.p (u+d) r) (Q.p (u+d) (r+1)) := by
  rw [w.high hr,w.high (by omega : m ≤ r+1)]
  exact (hp u w.le _).same fun i _ hi =>
    w.old (.inl (Nat.lt_of_le_of_lt hi (P.lt w.pos _)))

end Slide

theorem Live.slide (hl : Q.Live) (hq : Q.Marked) : Slide Q Q.turn Q.root Q.w Q.top := by
  have := hl.lt
  refine ⟨hl.pos,Nat.le_of_lt hl.lt,rfl,?_,?_,?_,?_⟩
  · intro i r h
    exact turn_old (by omega) _
  · intro r hr
    rw [hl.root_w,hl.turn_seam,seam,if_neg (by omega : ¬r < Q.top)]
  · intro r hr
    rw [hl.root_w]
    exact hl.turn_ret hq hr
  exact fun hi hi' => hl.turn_copy hi hi'

end BM.Table
