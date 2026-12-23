import FreeForkForest
/-! Move the fences past a seam and apply the result to all terms. -/
namespace BM.Table.Free.Fork
set_option autoImplicit false
variable {P Q : Table 3} {i j x y z k : Nat}

section
variable (a : Forest P) (l : P.Live)
include a l

theorem Forest.fence_copy (si : P.root < i) (ni : i ≤ P.n) (f : Fenced P x i) :
    Fenced P.turn (move P.root P.w x) (i+P.w) := by
  have w := l.root_w
  intro j hj hn
  have old (b : x < P.root) (c : x < j) (e : j < P.n) :
      0 < P.p j 1 → x ≤ P.p j 1 := by
    by_cases r : j < i
    · exact f c r
    exact fun p => Nat.le_trans (Nat.le_of_lt b) (a.rootSpan l (by omega) e p)
  rcases Nat.lt_trichotomy j P.n with b|b|b
  · have u : x < P.root := by
      apply Nat.lt_of_not_le
      intro ge
      rw [move_ge ge] at hj
      omega
    rw [move_lt u] at hj ⊢
    rw [turn_old b]
    exact old u hj b
  · subst j
    have u : x < P.root := by
      apply Nat.lt_of_not_le
      intro ge
      rw [move_ge ge] at hj
      omega
    rw [move_lt u,l.turn_seam,BM.Table.seam]
    split
    · exact fun p => Nat.le_trans (Nat.le_of_lt u) (a.rootFirst l p)
    exact f u si
  have root : P.root < j-P.w := by omega
  have before : j-P.w < i := by omega
  have lower : x < j-P.w := by
    by_cases h : x < P.root
    · omega
    rw [move_ge (Nat.le_of_not_lt h)] at hj
    omega
  rw [show j = j-P.w+P.w by omega, l.turn_copy root (by omega)]
  intro pos
  have u : 0 < P.p (j-P.w) 1 := by
    apply Nat.lt_of_not_le
    intro e
    rw [Nat.eq_zero_of_le_zero e,move_lt l.pos] at pos
    omega
  exact move_le_iff.mpr (f lower before u)

theorem Forest.run_copy (si : P.root < i) (ni : i ≤ P.n)
    (p : 0 < P.p i 1) :
    Leaves P.turn (move P.root P.w (P.p i 1)) (i+P.w) := by
  have root : P.root ≤ P.p i 1 := by
    rcases Nat.eq_or_lt_of_le ni with eq|lt
    · subst i;exact a.rootFirst l p
    exact a.rootSpan l si lt p
  intro j hj hn
  rw [move_ge root] at hj
  have h := (a ni).run p (j:=j-P.w) (by omega) (by omega)
  have u : P.root ≤ j-P.w := by omega
  have m := Demotion.high_move (r:=2) l (show j-P.w ≤ P.n by omega)
  rw [move_ge u,show j-P.w+P.w=j by omega] at m
  rw [m]
  exact Nat.lt_of_lt_of_le h (move_low _ _ _)

theorem Forest.copy (si : P.root < i) (ni : i ≤ P.n) : Local P.turn (i+P.w) := by
  have old := a ni
  have pos (v : Nat) (h : 0 < move P.root P.w v) : 0 < v := by
    apply Nat.lt_of_not_le
    intro e
    rw [Nat.eq_zero_of_le_zero e,move_lt l.pos] at h
    omega
  have s := l.turn_copy si ni
  constructor
  · rw [s,Demotion.high_move l (Nat.le_trans (P.le _ _) ni),old.base,move_lt l.pos]
  · rw [s,s];exact move_le_iff.mpr old.high
  · rw [s,s]
    exact fun hp => move_le_iff.mpr (old.order (pos _ hp))
  · rw [s]; exact a.fence_copy l si ni old.low
  · rw [s]; exact a.fence_copy l si ni old.mid
  · rw [s]; exact a.fence_copy l si ni old.top
  rw [s]
  exact fun hp => a.run_copy l si ni (pos _ hp)

theorem Forest.turn : Forest P.turn := by
  intro i hi
  rcases Demotion.addr l hi with h | ⟨j,hx,hy,rfl⟩
  · exact (a (Nat.le_of_lt h)).restrict (fun _ v => turn_old (Nat.lt_of_le_of_lt v h))
  rcases Nat.eq_or_lt_of_le hx with h | h
  · rw [←h,move_self,l.root_w]
    exact a.seam l
  rw [move_ge hx]
  exact a.copy l h hy

end

theorem Forest.expand (a : Forest P) (x : Nat) : Forest (P.expand x) := by
  by_cases l : P.Live
  · rw [l.expand]
    apply Forest.drop
    induction x with
    | zero => exact a
    | succ i ih => exact ih.turn (l.pump i)
  rw [inert l]
  exact a.drop

theorem Forest.desc (a : Forest P) (s : Desc P Q) : Forest Q := by
  induction s with
  | refl => exact a
  | cons b _ ih =>
    obtain ⟨_,j,rfl⟩ := b
    exact ih (a.expand j)

theorem forest_line (k : Nat) : Forest (seed.expand k) := by
  intro i hi
  rw [size] at hi
  by_cases t : i=0
  · subst i;constructor <;> simp [Fenced]
  by_cases t : i=1
  · subst i
    constructor <;> simp [first,Fenced]
  have g := third (show 2 ≤ i by omega) hi
  have l : (seed.expand k).p 2 1 = 0 := expand_old (by decide : 2 < seed.n) k 1
  have m : (seed.expand k).p 2 2 = 1 := expand_old (by decide : 2 < seed.n) k 2
  by_cases t : i=2
  · subst i; constructor <;> simp [l,m,g,first,Fenced] <;> intros <;> omega
  have f := link (show 3 ≤ i by omega) hi (Nat.le_refl 1) (by decide)
  have b := link (show 3 ≤ i by omega) hi (by decide) (Nat.le_refl 2)
  constructor
  · rw [g,first]
  · rw [g,b]; omega
  · rw [f,b]; omega
  · rw [f];intro j v e;omega
  · rw [b];intro j v e;omega
  · rw [g];intro j v e;omega
  · rw [f];intro _ j v e;rw [third (by omega) (by omega)];omega

theorem low_block (s : Desc (seed.expand k) P) (hi : i ≤ P.n) (h : 0 < P.p i 1) :
    Leaves P (P.p i 1) i ∧ Fenced P (P.p i 1) i := by
  have c := (forest_line k).desc s hi
  exact ⟨c.run h,c.low⟩

#print axioms low_block
end BM.Table.Free.Fork
