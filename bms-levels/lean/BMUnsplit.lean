import BMSplitRank
/-!
Collapse the inserted point onto its anchor. A genuine match between
distinct old columns can only come from an old match.
-/
namespace BM

def crush (a i : Nat) := if i ≤ a then i else i-1

namespace Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

namespace Split

theorem recover (w : Split P Q a t l) (hi : i ≤ Q.n) (hr : 0 < r)
    (e : i = a+1 → t < r) : crush a (Q.p i r) = P.p (crush a i) r := by
  by_cases hx : i ≤ a
  · rw [w.old hx]
    simp [crush,hx,Nat.le_trans (P.le i r) hx]
  by_cases he : i = a+1
  · subst i
    rw [w.high (e rfl)]
    simp [crush,Nat.not_succ_le_self,P.le _ _]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [w.shift (by omega) (by rw [w.len] at hi;omega) _ hr]
  have h1 := w.lim_hi (i := j) (r := r)
  have h2 := w.lim_lo (i := j) (r := r)
  unfold crush move
  repeat' first | split | rfl | omega

theorem collapse (w : Split P Q a t l) (hx : x ≤ Q.n) (hr : 0 < r)
    (c : Chain Q r x y) : Chain P r (crush a x) (crush a y) := by
  apply c.map
  intro i _ hi
  by_cases e : i = a+1 ∧ r ≤ t
  · rw [e.1,w.low hr e.2]
    simp only [crush,Nat.not_succ_le_self,Nat.le_refl,↓reduceIte,Nat.add_sub_cancel]
    exact .refl _
  rw [w.recover (by omega) hr (by omega)]
  exact .one _ _ _

theorem pair (w : Split P Q a t l) (d : Pair Q r i x) (hr : 0 < r)
    (e : i = a+1 → t < r+1) (ex : i = a → x ≠ a+1) : Pair P r (crush a i) (crush a x) := by
  have h0 := d.pos
  have h1 := d.lt
  have h2 := d.le
  have h3 := w.len
  have hh := w.pos
  have := w.lt
  have := w.le
  have e' : x = a+1 → t < r+1 := by
    intro he
    by_cases hl : r+1 ≤ t
    · have eq := d.eq
      rw [he,w.low (by omega : 0 < r+1) hl] at eq
      have := Q.lt h0 (r+1)
      omega
    omega
  refine ⟨d.row,by unfold crush;split <;> omega,
    by unfold crush;split <;> split <;> omega,by unfold crush;split <;> omega,
    w.collapse d.le hr d.path,?_⟩
  rw [← w.recover (by omega : i ≤ Q.n) (by omega : 0 < r+1) e,
    ←w.recover d.le (by omega : 0 < r+1) e',d.eq]

theorem inc (w : Split P Q a t l) (hi : 0 < i) (e : i ≠ a) :
    Q.incoming i ≤ P.incoming (crush a i) := by
  by_cases he : Q.incoming i = 0
  · omega
  obtain ⟨x,hx,hx',eq⟩ := incoming_of_edge hi (Nat.pos_of_ne_zero he)
  have k : x = a+1 → t < Q.incoming i := by
    intro hy
    by_cases ht : Q.incoming i ≤ t
    · rw [hy,w.low (Nat.pos_of_ne_zero he) ht] at eq;omega
    omega
  have := w.pos
  apply incoming_hi (by unfold crush;split <;> omega) (Nat.pos_of_ne_zero he)
  rw [← w.recover hx' (Nat.pos_of_ne_zero he) k,eq]

theorem earlier (w : Split P Q a t l) (hi : 0 < i) (ha : i < a) :
    Q.incoming i = P.incoming i := by
  have h1 := w.inc hi (Nat.ne_of_lt ha)
  rw [crush,if_pos (Nat.le_of_lt ha)] at h1
  apply Nat.le_antisymm h1
  by_cases he : P.incoming i = 0
  · omega
  obtain ⟨x,hx,hx',eq⟩ := incoming_of_edge hi (Nat.pos_of_ne_zero he)
  by_cases hl : x ≤ a
  · exact incoming_hi hi (Nat.pos_of_ne_zero he) ((w.old hl _).trans eq)
  exact incoming_hi hi (Nat.pos_of_ne_zero he)
    ((w.less (by omega : a < x) hx' (Nat.pos_of_ne_zero he) (by omega)).trans eq)

theorem anchor (w : Split P Q a t l) : Q.incoming a = t := by
  have h1 := incoming_hi w.pos w.row (w.low w.row (Nat.le_refl _))
  have hw := w.row
  have hn := w.len
  obtain ⟨i,hi,hi',e⟩ := incoming_of_edge w.pos (show 0 < Q.incoming a by omega)
  by_cases hr : t < Q.incoming a
  · by_cases eq : i = a+1
    · rw [eq,w.high hr] at e
      have := P.lt w.pos (Q.incoming a);omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have z := w.recover hi' (Nat.lt_trans hw hr) (by omega)
    rw [e] at z
    simp only [crush,Nat.le_refl,show ¬ j+1 ≤ a by omega,↓reduceIte,Nat.succ_sub_one] at z
    rcases Nat.lt_trichotomy j l with h|h|h
    · rw [w.inner (by omega) h (Nat.lt_trans hw hr),←z,move_self] at e
      omega
    · subst j
      rw [w.last (Nat.lt_trans hw hr),if_neg,←z,move_self] at e
      · omega
      intro f
      have := f.2.2;omega
    exact False.elim (w.late h hr z.symm)
  omega

end Split
end BM.Table
