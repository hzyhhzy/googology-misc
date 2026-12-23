import FreeStreamCert
import BMPeriod

namespace BM.Table.Free.RowLE.Stream
set_option autoImplicit false
variable {h i j k a r : Nat} {P Q : Table h}
variable {L : List Edge} {D : Plan}

theorem check.expansion (d : check P Q D L) (k : Nat) :
    Related (rules L d.1) (label P) (P.expand k) (Q.expand k) := by
  obtain ⟨l,b,en,er,_⟩ := d.2
  have ew : P.w = Q.w := by unfold w; rw [en,er]
  refine ⟨by rw [l.expand_n,b.expand_n,en,ew],?_⟩
  intro x hx hn
  by_cases old : x < P.n
  · have lt : x < Q.n := by omega
    have labs : ∀ a, a < P.n → label P a = tag P a := by
      intro a ha
      simpa only [Nat.zero_mul,move_zero] using label_move ha 0
    refine ⟨_,(d.pair hx (Nat.le_of_lt old)).shift (F:=id) rfl (labs _ old) ?_ ?_ ?_⟩
    · exact fun r _ _ => labs _ (cell_lt l hx (Nat.le_of_lt old) r)
    · intro r _
      rw [expand_old old,cell,if_neg (Nat.ne_of_lt old)];rfl
    intro r _
    rw [expand_old lt,cell,if_neg (Nat.ne_of_lt lt)];rfl
  obtain ⟨i,a,hi,s,t,ex⟩ := l.block (Nat.le_trans (Nat.le_of_lt l.lt) (Nat.le_of_not_lt old)) hn
  rw [ex]
  have pos := l.pos
  rcases Nat.eq_or_lt_of_le s with rfl|ha
  · cases i with
    | zero => simp only [Nat.zero_mul,Nat.add_zero] at ex; have := l.lt; omega
    | succ j =>
      refine ⟨_,(d.pair l.npos (Nat.le_refl _)).shift (F:=move P.root (j*P.w)) (move_lt pos _) ?_ ?_ ?_ ?_⟩
      · rw [label_copy (Nat.le_refl _) l.lt,tag,if_pos rfl]
      · exact fun r _ _ => label_move (cell_lt l l.npos (Nat.le_refl _) r) j
      · intro r _
        rw [seam_copy l hi,cell,if_pos rfl]
      intro r _
      rw [er,ew,seam_copy b hi,cell,if_pos en]
  have pa : 0 < a := by omega
  refine ⟨_,(d.pair pa (Nat.le_of_lt t)).shift (F:=move P.root (i*P.w)) (move_lt pos _) ?_ ?_ ?_ ?_⟩
  · rw [label_copy (Nat.le_of_lt ha) t,tag,if_neg (Nat.ne_of_lt t)]
  · exact fun r _ _ => label_move (cell_lt l pa (Nat.le_of_lt t) r) i
  · intro r _
    rw [l.expand_copy ha t hi,cell,if_neg (Nat.ne_of_lt t)]
  intro r _
  rw [ew,er,b.expand_copy (by omega : Q.root < a) (by omega : a < Q.n) hi,
    cell,if_neg (by omega : a ≠ Q.n)]

theorem check.rank [Rank h] (d : check P Q D L) : P ≼ʳ Q := by
  apply Weak.of_terms
  intro k _
  exact (d.expansion k).rank.thenBelow (expand_below d.2.2.1.npos k)

end BM.Table.Free.RowLE.Stream

#print axioms BM.Table.Free.RowLE.Stream.check.rank
