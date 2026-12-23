import FreeSafe
/-! Safe addresses continue to be safe when the last controller makes one copy. -/
namespace BM.Table.Free.Demotion
set_option autoImplicit false
variable {r u w a b i j k s t x y d e : Nat}
variable {P Q : Table (r+1)}
variable {R C : Nat → Nat → Prop}

theorem high_move (l : Q.Live) (hi : i ≤ Q.n) :
    Q.turn.p (move Q.root Q.w i) (r+1) = move Q.root Q.w (Q.p i (r+1)) := by
  rcases Nat.lt_trichotomy i Q.root with p | p | p
  · rw [move_lt p,turn_old (Nat.lt_trans p l.lt),
      move_lt (Nat.lt_of_le_of_lt (Q.le _ _) p)]
  · subst i
    rw [move_self,l.root_w,l.turn_seam,seam,if_neg (Nat.not_lt.mpr Q.top_le),
      move_lt (Q.lt l.pos _)]
  rw [move_ge (Nat.le_of_lt p),l.turn_copy p hi]

theorem addr (l : Q.Live) (hi : i ≤ Q.turn.n) :
    i < Q.n ∨ ∃ j, Q.root ≤ j ∧ j ≤ Q.n ∧ i = move Q.root Q.w j := by
  by_cases p : i < Q.n
  · exact .inl p
  rw [turn_n] at hi
  have b := l.root_w
  refine .inr ⟨i-Q.w,by omega,by omega,?_⟩
  rw [move_ge (by omega : Q.root ≤ i-Q.w)]
  omega

theorem Safe.turn (d : Safe Q R) (l : Q.Live) :
    Safe Q.turn (Lift Q.root Q.w R) := by
  have h := l.root_w
  refine ⟨fun t => t.mono d.le,?_,?_⟩
  · intro a b m ab bn
    rcases addr l bn with e|⟨j,jr,js,rfl⟩
    · rw [turn_old e]
      exact .old (d.down (m.before d.le (by omega)) ab (by omega)) (by
        have t := Q.le b r;omega)
    obtain ⟨c,p,rfl⟩ := m.source d.le
    have cj := ref_lt ab
    rcases Nat.eq_or_lt_of_le jr with t|t
    · subst j
      rw [move_lt cj,move_self,l.root_w,l.turn_seam,seam]
      by_cases g : r < Q.top
      · rw [if_pos g]
        have v : Q.p Q.n (r+1) = Q.root := by
          have := Q.top_le
          rw [l.root_eq,show Q.top = r+1 by omega]
        have nn : R c Q.n := d.up (Nat.le_refl _) (by rw [v];exact p) (by rw [v];exact cj)
        exact .old (d.down nn (Nat.lt_trans cj l.lt) (Nat.le_refl _))
          (by rw [h];exact Q.lt l.npos _)
      rw [if_neg g]
      exact .old (d.down p cj js) (by rw [h];exact Nat.lt_trans (Q.lt l.pos _) l.lt)
    rw [move_ge jr,l.turn_copy t js]
    exact .fresh (d.down p cj js)
  intro a i hi m k
  rcases addr l hi with e|⟨j,_,js,rfl⟩
  · rw [turn_old e] at m k
    exact .old (d.up (Nat.le_of_lt e) (m.before d.le (by
      have t := Q.le i (r+1);omega)) k) (by omega)
  rw [high_move l js] at m k
  obtain ⟨c,p,rfl⟩ := m.source d.le
  exact .fresh (d.up js p (ref_lt k))

end BM.Table.Free.Demotion
