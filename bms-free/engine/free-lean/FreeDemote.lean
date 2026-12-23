import FreeDemoteLast
/-! Simultaneous demotion gives a rank upper bound at every height. -/
namespace BM.Table.Free.Demotion
set_option autoImplicit false
variable {r u w a b i j k s t x y d e : Nat}
variable {P Q : Table (r+1)}
variable {R C : Nat → Nat → Prop}

theorem Cert.expand (z : Cert P Q R C) (d : Aligned P Q) (k : Nat) :
    ∃ R' C', Cert (P.expand k) (Q.expand k) R' C' := by
  rw [d.left.expand,d.right.expand]
  have pump : ∀ n, ∃ R' C', Cert (P.pump n) (Q.pump n) R' C' ∧
      Aligned (P.pump n) (Q.pump n) := by
    intro n
    induction n with
    | zero => exact ⟨_,_,z,d⟩
    | succ n ih =>
      obtain ⟨_,_,v,a⟩ := ih
      exact ⟨_,_,v.turn a,a.turn v.size⟩
  obtain ⟨_,_,v,_⟩ := pump k
  exact ⟨_,_,v.drop⟩

variable [rk : Rank (r+1)]

theorem Cert.rank (z : Cert P Q R C) : P ≼ʳ Q := by
  induction Q using (Below.wellFounded (r+1)).induction generalizing P R C with
  | h Q ih =>
    have n := z.size
    by_cases hl : P.Live
    · rcases z.split hl with d|⟨h,g,ab,m⟩
      · apply Weak.of_terms
        intro k _
        obtain ⟨_,_,v⟩ := z.expand d k
        have t := expand_below d.right.npos k
        exact (ih _ t v).thenBelow t
      obtain ⟨l,v⟩ := z.lower h g ab m
      have t : eraseTop Q.lower ≺ʳ Q := (erase_thin Q.lower).rank.thenBelow l.lower_below
      exact (ih _ t v).trans t.weak
    apply Weak.of_terms
    intro k hn
    rw [inert hl]
    have t := (drop_step (by omega : 0 < Q.n)).below
    exact (ih _ t z.drop).thenBelow t

end BM.Table.Free.Demotion
