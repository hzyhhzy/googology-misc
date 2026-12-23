import FreeRowTurn

namespace BM.Table.Free
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

variable {E : Rules}
namespace Related

theorem expand (d : Related E f P Q) (k : Nat) :
    ∃ g, Related E g (P.expand k) (Q.expand k) := by
  by_cases l : P.Live
  · obtain ⟨_,_,_,l',_⟩ := d.first l
    rw [l.expand,l'.expand]
    have pump : ∀ n, ∃ g, Related E g (P.pump n) (Q.pump n) := by
      intro n
      induction n with
      | zero => exact ⟨_,d⟩
      | succ n ih =>
        obtain ⟨_,a⟩ := ih
        exact ⟨_,a.turn (l.pump n)⟩
    obtain ⟨_,e⟩ := pump k
    exact ⟨_,e.drop⟩
  rw [inert l,inert (d.quiet l)]
  exact ⟨_,d.drop⟩

variable [R : Rank h]

theorem rank (d : Related E f P Q) : P ≈ʳ Q := by
  induction P using (Below.wellFounded h).induction generalizing Q f with
  | h P ih =>
    have size := d.size
    constructor
    · apply Weak.of_terms
      intro k hn
      obtain ⟨_,e⟩ := d.expand k
      exact (ih _ (expand_below hn _) e).1.thenBelow (expand_below (by omega) _)
    apply Weak.of_terms
    intro k hn
    obtain ⟨_,e⟩ := d.expand k
    have a := expand_below (by omega : 0 < P.n) k
    exact (ih _ a e).2.thenBelow a

end Related
end BM.Table.Free
