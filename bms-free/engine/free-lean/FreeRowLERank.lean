import FreeRowLETurn

namespace BM.Table.Free.RowLE
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

variable {E : Rules}
namespace Related


theorem aligned (d : Related E f P Q) (l : P.Live)
    (b : Last E f P Q g) (t : Q.top = g P.top) (k : Nat) :
    ∃ F, Related E F (P.expand k) (Q.expand k) := by
  have hq := (d.first l).choose_spec.2.2
  have pump : ∃ F, Related E F (P.pump k) (Q.pump k) ∧ Last E F (P.pump k) (Q.pump k) g := by
    induction k with
    | zero => exact ⟨_,d,b⟩
    | succ n ih =>
      obtain ⟨_,a,bt⟩ := ih
      exact ⟨_,a.turn (l.pump n) bt (by rw [hq.pump_top,l.pump_top,t])⟩
  obtain ⟨_,e,_⟩ := pump
  rw [l.expand,hq.expand]
  exact ⟨_,e.drop⟩

variable [R : Rank h]

theorem rank (d : Related E f P Q) : P ≼ʳ Q := by
  induction Q using (Below.wellFounded h).induction generalizing P f with
  | h Q ih =>
    by_cases l : P.Live
    · obtain ⟨_,b,le,live⟩ := d.first l
      rcases Nat.eq_or_lt_of_le le with t|lt
      · apply Weak.of_terms
        intro k _
        obtain ⟨_,e⟩ := d.aligned l b t.symm k
        have down := expand_below live.npos k
        exact (ih _ down e).thenBelow down
      have down := live.lower_below
      exact (ih _ down (d.lower l b lt)).trans down.weak
    apply Weak.of_terms
    intro k hn
    rw [inert l]
    have down := (drop_step (d.size ▸ hn : 0 < Q.n)).below
    exact (ih _ down d.drop).thenBelow down

end Related
end BM.Table.Free.RowLE
