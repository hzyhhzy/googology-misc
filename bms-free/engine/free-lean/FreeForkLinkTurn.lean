import FreeForkLink

namespace BM.Table.Free.Fork
set_option autoImplicit false
variable {P Q : Table 3} {i j x y k : Nat}

section
variable (a : Links P) (l : P.Live)
include a l

theorem Links.copy (si : P.root < i) (ni : i ≤ P.n) : Link P.turn (i+P.w) := by
  have old := a.atCol ni
  have pos (v : Nat) (h : 0 < move P.root P.w v) : 0 < v := by
    apply Nat.lt_of_not_le
    intro e
    rw [Nat.eq_zero_of_le_zero e,move_lt l.pos] at h
    omega
  have s := l.turn_copy si ni
  constructor
  · rw [s,s]
    exact a.middle_move l old.high (Nat.le_trans (P.le _ _) ni)
  · rw [s,s]
    exact fun h => a.middle_move l (old.skip (pos _ h)) (Nat.le_trans (P.le _ _) ni)
  rw [s]
  intro h j hj hn
  have p := pos _ h
  have root : P.root ≤ P.p i 1 := by
    rcases Nat.eq_or_lt_of_le ni with eq|lt
    · subst i;exact a.forest.rootFirst l p
    exact a.forest.rootSpan l si lt p
  rw [move_ge root] at hj
  have u : P.root < j-P.w := by omega
  have t := old.fill p (j:=j-P.w) (by omega) (by omega)
  have eq := l.turn_copy u (by omega) 1
  rw [show j-P.w+P.w=j by omega] at eq
  rw [eq]
  exact Nat.lt_of_lt_of_le t (move_low _ _ _)

theorem Links.turn : Links P.turn := by
  refine ⟨a.forest.turn l,?_⟩
  intro i hi
  rcases Demotion.addr l hi with h | ⟨j,hx,hy,rfl⟩
  · exact (a.atCol (Nat.le_of_lt h)).restrict (fun _ v => turn_old (Nat.lt_of_le_of_lt v h))
  rcases Nat.eq_or_lt_of_le hx with h | h
  · rw [←h,move_self,l.root_w]
    exact a.seam l
  rw [move_ge hx]
  exact a.copy l h hy

end

theorem Links.expand (a : Links P) (x : Nat) : Links (P.expand x) := by
  by_cases l : P.Live
  · rw [l.expand]
    apply Links.drop
    induction x with
    | zero => exact a
    | succ i ih => exact ih.turn (l.pump i)
  rw [inert l]
  exact a.drop

theorem Links.desc (a : Links P) (s : Desc P Q) : Links Q := by
  induction s with
  | refl => exact a
  | cons b _ ih =>
    obtain ⟨_,j,rfl⟩ := b
    exact ih (a.expand j)

theorem linked_line (k : Nat) : Links (seed.expand k) := by
  refine ⟨forest_line k,?_⟩
  intro i hi
  rw [size] at hi
  by_cases t : i=0
  · subst i;constructor <;> simp <;> exact .refl _
  by_cases t : i=1
  · subst i;constructor <;> simp [first] <;> exact .refl _
  have g := third (show 2 ≤ i by omega) hi
  have l : (seed.expand k).p 2 1 = 0 := expand_old (by decide : 2 < seed.n) k 1
  have m : (seed.expand k).p 2 2 = 1 := expand_old (by decide : 2 < seed.n) k 2
  have climb (x : Nat) (h : 1 ≤ x) (hx : x ≤ k+2) : Chain (seed.expand k) 2 x 1 := by
    induction x using Nat.strongRecOn with
    | ind j ih =>
      rcases Nat.eq_or_lt_of_le h with e|e
      · rw [e]; exact .refl _
      apply Chain.step
      by_cases t : j=2
      · rw [t,m];exact .refl _
      rw [link (show 3 ≤ j by omega) hx (by decide) (Nat.le_refl 2)]
      exact ih _ (by omega) (by omega) (by omega)
  by_cases t : i=2
  · subst i; constructor <;> simp [l,m,g] <;> exact .refl _
  have f := link (show 3 ≤ i by omega) hi (Nat.le_refl 1) (by decide)
  have b := link (show 3 ≤ i by omega) hi (by decide) (Nat.le_refl 2)
  constructor
  · rw [g,b]; exact climb _ (by omega) (by omega)
  · rw [f,b]; exact fun _ => .refl _
  rw [f];intro _ j v e;omega

theorem ancestors (s : Desc (seed.expand k) P) (hi : i ≤ P.n) (h : 0 < P.p i 1) :
    Chain P 2 (P.p i 1) (P.p i 2) ∧ Chain P 2 (P.p i 2) (P.p i 3) ∧
    ∀ ⦃j⦄, P.p i 1 < j → j < i → P.p i 1 ≤ P.p j 1 := by
  have a := (linked_line k).desc s
  have c := a.atCol hi
  exact ⟨c.skip h,c.high,fun _ l u => (a.forest hi).low l u (c.fill h l u)⟩

#print axioms ancestors
end BM.Table.Free.Fork
