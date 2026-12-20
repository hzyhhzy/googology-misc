import BMKeepPair
/-! The record invariant is preserved by every reference update. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


namespace Update

theorem carried (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a) :
    Node Q (newRow a p q e) g i := by
  obtain ⟨reg,scr⟩ := w.ready hi ha
  have row : newRow a p q e i = e i := by rw [newRow,if_pos ha]
  refine ⟨hi,by rw [row];exact (w.entry hi ha).rows,reg,
    by rw [row];exact w.keep_cap hi ha,scr,?_⟩
  intro r y hr he pair
  rw [row] at he
  rcases Nat.lt_or_ge q y with later|part
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt later)
    exact w.outer_safe ha (by omega) hr he pair
  rcases Nat.lt_or_ge y G.root with early|new
  · exact w.fixed early hr he pair
  have hs : 1 < G.top := by
    rcases w.kind with ⟨_,ea,_,_,eq,_⟩|⟨z,_⟩
    · have := w.live.pos;omega
    exact z
  rcases Nat.eq_or_lt_of_le new with eq|lt
  · subst y;exact w.initial_match hs hr he pair
  exact w.projected_match hs (Nat.le_trans ha w.span.2.1) lt
    (Nat.le_trans part w.span.2.2.2) hr he pair

theorem book (w : Update P Q X Z C G d a s p q e f g) :
    Book Q (newRow a p q e) g := by
  refine ⟨w.result,?_⟩
  intro i hi hi'
  rcases Nat.lt_or_ge a i with middle|low
  · rcases Nat.lt_or_ge q i with tail|inside
    · exact w.later tail hi'
    exact w.middle middle inside
  exact w.carried hi low

end Update

theorem Edit.book (w : Edit P Q X Z C G d a s p q) (book : Book P e f) :
    ∃ e' f', Book Q e' f' := ⟨_,_,(w.update book).book⟩

end BM.Table
