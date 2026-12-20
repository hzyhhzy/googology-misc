import BMTwin
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

theorem Marked.from_drop (hm : P.drop.Marked) (hn : 0 < P.n)
    (ok : ∀ r, 0 < r → P.p P.n (r+1) ≠ 0 → Chain P r (P.p P.n r) (P.p P.n (r+1))) :
    P.Marked := hm.extend (P.take_pre _) (by rw [drop_n];omega) ok

namespace Twin

theorem prior_map (w : Twin P Q a t) :
    Emb P.drop Q (move a 1) := w.bottom.rebase.toEmb.extend (Q.take_pre _)

theorem prior_path (w : Twin P Q a t) (hi : i < P.n) (c : Chain P r i j) :
    Chain Q r (move a 1 i) (move a 1 j) := by
  have h : i ≤ P.drop.n := by rw [drop_n];omega
  exact w.prior_map.path h (c.cut (P.take_pre _) h)

theorem marked (w : Twin P Q a t) (mp : P.Marked) : Q.Marked := by
  have hn : 0 < P.n := Nat.lt_trans w.pos w.lt
  apply Marked.from_drop (w.bottom.marked (mp.take _)) (by rw [w.len];omega)
  intro r hr ne
  have hu : r < P.top := by
    by_cases e : P.top < r+1
    · exact False.elim (ne (w.late e))
    omega
  rw [w.low hr hu,w.last _ (by omega : 0 < r+1)]
  have e := w.prior_path (P.lt hn r)
    (mp _ (Nat.le_refl _) r)
  split
  · rename_i he
    have hl : P.Live := by unfold Live;omega
    rw [he.1,←hl.root_eq,he.2.1,move_self] at e
    exact e.trans (w.path hr (by have := he.2.2;omega))
  exact e

theorem lift_edge (w : Twin P Q a t) (ha : a < i) (hi : i ≤ P.n)
    (hl : i = P.n → r < P.top) : Q.p (i+1) r = move a 1 (P.p i r) := by
  by_cases h0 : r = 0
  · rw [h0,base,base,move_ge (by omega)]
    omega
  rcases Nat.eq_or_lt_of_le hi with he|he
  · subst i
    rw [←w.len,w.low (by omega : 0 < r) (hl rfl)]
  exact w.copy ha he r (by omega)

theorem ordinary (w : Twin P Q a t) (op : P.Ordinary) : Q.Ordinary := by
  intro x hx r
  have hn := w.lt
  rw [w.len] at hx
  by_cases le : x ≤ a
  · rw [w.old le,w.old le]
    exact (op x (by omega) r).same (fun _ _ h => w.old (Nat.le_trans h
      (Nat.le_trans (P.le _ _) le)) _)
  by_cases he : x = a+1
  · subst x
    have heq : Q.p (a+1) r = if r ≤ t then a else P.p a r := by
      by_cases e : r = 0
      · simp [e]
      exact w.tip _ (by omega)
    rw [heq,w.tip _ (by omega : 0 < r+1)]
    by_cases ht : r+1 ≤ t
    · rw [if_pos ht,if_pos (by omega : r ≤ t)]
      exact .refl _
    rw [if_neg ht]
    split
    · rw [← w.old (Nat.le_refl _)]
      exact .one _ _ _
    exact (op a (by omega) r).same (fun _ _ h => w.old (Nat.le_trans h (P.le _ _)) _)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have ha : a < i := by omega
  by_cases nz : Q.p (i+1) (r+1) = 0
  · rw [nz];exact .zero _ _ _
  have top : i = P.n → r < P.top := by
    intro en
    subst i
    rw [←w.len] at nz
    by_cases e : P.top < r+1
    · exact False.elim (nz (w.late e))
    omega
  rw [w.lift_edge ha (by omega) top]
  have e := w.prior_path (Nat.lt_of_lt_of_le (P.lt (by omega : 0 < i) r) (by omega))
    (op i (by omega) r)
  change Chain Q (r+1) _ (Q.p (i+1) (r+1))
  rcases Nat.eq_or_lt_of_le (show i ≤ P.n by omega) with en|en
  · subst i
    rw [←w.len,w.last _ (by omega : 0 < r+1)]
    split
    · rename_i ef
      have hp : P.Live := by unfold Live;have := top rfl;omega
      have d : P.p P.n (r+1) = a := by rw [ef.1,←hp.root_eq,ef.2.1]
      rw [d,move_self] at e
      exact e.trans (w.path (by omega) (by rw [ef.1];exact ef.2.2))
    exact e
  rw [w.copy ha en _ (by omega : 0 < r+1)]
  exact e

end Twin
end BM.Table
