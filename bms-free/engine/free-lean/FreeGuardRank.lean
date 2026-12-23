import FreeGuardTurn
/-! Align the last parent along the certified chain. -/
namespace BM.Table.Free.Guard
set_option autoImplicit false
variable {h r a b i j k s : Nat} {P Q T : Table h}

theorem top_eq (l : P.Live)
    (d : ∀ s, P.top ≤ s → P.p P.n s = Q.p Q.n s) : P.top = Q.top := by
  have p := l.pos
  rw [l.root_eq] at p
  symm
  apply Q.control_unique
  · exact .inr (by rw [←d _ (Nat.le_refl _)];omega)
  intro t ht
  rw [←d t (Nat.le_of_lt ht),top_zero ht]

theorem together (l : P.Live)
    (d : ∀ s, P.top ≤ s → P.p P.n s = Q.p Q.n s) : Aligned P Q := by
  have t := top_eq l d
  have q : Q.Live := by rw [Live,←t];exact l
  exact ⟨l,q,by rw [l.root_eq,q.root_eq,←t,d _ (Nat.le_refl _)],t⟩

theorem Cert.split (z : Cert P Q r) (l : P.Live) :
    Aligned P Q ∨ (P.top ≤ r ∧ Q.top = r ∧ P.p P.n r < Q.p Q.n r) := by
  have e := z.size
  have lp : 0 < P.top := l
  have same : ∀ s, 0 < s → s ≠ r → P.p P.n s = Q.p Q.n s := by
    intro s ps ne
    rw [←e]
    exact z.same (Nat.le_refl _) s ps ne
  by_cases m : r < P.top
  · exact .inl (together l (fun s hs => same _ (by omega) (by omega)))
  have f := (z.link (Nat.le_refl _)).le
  rw [e] at f
  rw [e]
  rcases Nat.eq_or_lt_of_le f with eq|lt
  · left
    apply together l
    intro s hs
    by_cases er : s = r
    · rw [er,e,eq]
    exact same _ (by omega) er
  right
  refine ⟨by omega,?_,lt⟩
  apply Q.control_unique
  · exact .inr (by omega)
  intro s gt
  rw [←same s (by omega) (by omega),top_zero (by omega : P.top < s)]

/-- Erase the unwanted part of the inherited suffix above row r. -/
def cap (Q : Table h) (r : Nat) : Table h where
  n := Q.n
  p i s := if i = Q.n ∧ r < s then 0 else Q.p i s
  base i := by simp
  bound := by
    intro i s hs h
    split at h
    · contradiction
    rename_i e
    rw [if_neg e]
    exact Q.bound hs h

theorem cap_thin (Q : Table h) (r : Nat) : Thin (cap Q r) Q id := by
  refine Thin.ofEdges rfl (Nat.le_refl _) (fun h _ => h) ?_
  intro i hi s hs hp
  simp only [cap,id_eq] at hp ⊢
  split <;> simp_all

theorem cap_top (Q : Table h) (r : Nat) : (cap Q r).top ≤ r := by
  apply Nat.le_of_not_lt
  intro k
  have a : (cap Q r).Live := by rw [Live];omega
  have g := a.pos
  rw [a.root_eq] at g
  have v : (cap Q r).p (cap Q r).n (cap Q r).top = 0 := by
    change (if Q.n = Q.n ∧ r < (cap Q r).top then 0 else _) = 0
    rw [if_pos ⟨rfl,k⟩]
  omega

theorem Cert.lower (z : Cert P Q r) (_p : P.top ≤ r) (q : Q.top = r)
    (ab : P.p P.n r < Q.p Q.n r) : Q.Live ∧ Cert P (cap Q.lower r) r := by
  have l : Q.Live := by rw [Live,q];exact z.pos
  have e := z.size
  have n : (cap Q.lower r).n = Q.n := l.lower_n
  have v := cap_top Q.lower r
  have front : ∀ {i}, i < (cap Q.lower r).n → ∀ s, (cap Q.lower r).p i s = Q.p i s := by
    intro i h s
    have d : i < Q.lower.n := h
    simp only [cap,if_neg (show ¬(i = Q.lower.n ∧ r < s) by omega)]
    exact lower_old (by omega) s
  refine ⟨l,⟨z.pos,by omega,?_,?_⟩⟩
  · intro i hi s hs ne
    rw [z.same hi s hs ne]
    rcases Nat.eq_or_lt_of_le hi with h|h
    · rw [h,e]
      rcases Nat.lt_or_gt_of_ne ne with a|a
      · simp only [cap,l.lower_n,if_neg (show ¬(True ∧ r < s) by omega)]
        rw [l.lower_last,Table.seam,if_pos (by omega : s < Q.top)]
      simp only [cap,l.lower_n,if_pos (And.intro True.intro a),top_zero (by omega : Q.top < s)]
    exact (front (by omega) _).symm
  intro i hi
  have bn : (cap Q.lower r).p i r < (cap Q.lower r).n := by
    by_cases k : 0 < i
    · have := (cap Q.lower r).lt k r;omega
    have := l.npos
    have := (cap Q.lower r).le i r
    omega
  refine Link.trim (Q := Q) ?_ bn (by omega) front (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le hi with h|h
  · rw [h]
    have base := z.link (Nat.le_refl _)
    rw [e] at base ab ⊢
    simp only [cap,l.lower_n,if_neg (show ¬(True ∧ r < r) by omega)]
    rw [l.lower_last,Table.seam,q,if_neg (Nat.lt_irrefl r),l.root_eq,q]
    rcases base with f|f|f
    · exact .inl f
    · omega
    exact .inr (.inr (f.down ab (Q.lt l.npos r)))
  rw [front (by omega : i < (cap Q.lower r).n)]
  exact z.link hi

variable [rk : Rank h]

theorem Cert.rank (z : Cert P Q r) : P ≼ʳ Q := by
  induction Q using (Below.wellFounded h).induction generalizing P with
  | h Q ih =>
    have n := z.size
    by_cases hl : P.Live
    · rcases z.split hl with d|⟨p,q,m⟩
      · apply Weak.of_terms
        intro k _
        have t := expand_below d.right.npos k
        exact (ih _ t (z.expand d k)).thenBelow t
      obtain ⟨l,v⟩ := z.lower p q m
      have t : cap Q.lower r ≺ʳ Q := (cap_thin Q.lower r).rank.thenBelow l.lower_below
      exact (ih _ t v).trans t.weak
    apply Weak.of_terms
    intro k hn
    rw [inert hl]
    have t := (drop_step (by omega : 0 < Q.n)).below
    exact (ih _ t z.drop).thenBelow t

end BM.Table.Free.Guard

#print axioms BM.Table.Free.Guard.Cert.rank
