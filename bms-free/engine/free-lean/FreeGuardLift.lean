import FreeGuard
/-! Lift one choice of anchor through a single turn. -/
namespace BM.Table.Free.Guard
set_option autoImplicit false
variable {h r a b i j : Nat} {Q : Table h} {M : Model h r} {t : Tags}
variable {x y : Bool}

/-- Two labels per turn are needed if the chosen anchor is copied. -/
structure Plan (Q : Table h) (a b : Nat) (x y : Bool) : Prop where
  early : Q.root ≤ a → x ≠ y
  late : a < Q.root → x = false ∧ y = false
  base : x = false → b = a
  next : x = true → b = a+Q.w

theorem Plan.flip (v : Plan Q a b x y) (e : x ≠ y) : Q.root ≤ a := by
  apply Nat.le_of_not_lt
  intro d
  obtain ⟨l,k⟩ := v.late d
  exact e (l.trans k.symm)

def painting (M : Model h r) (Q : Table h) (t : Tags) (x y : Bool) : Tags :=
  fun i => if i < Q.n then M.dim x (t i) else M.dim y (t (i-Q.w))

theorem old (v : i < Q.n) :
    painting M Q t x y i = M.dim x (t i) := if_pos v

theorem copy (v : Q.n ≤ i) :
    painting M Q t x y i = M.dim y (t (i-Q.w)) := if_neg (Nat.not_lt.mpr v)

theorem at_move (d : Label M Q a t) (l : Q.Live) (v : Plan Q a b x y) (i : Nat) :
    painting M Q t x y (move Q.root Q.w i) = M.dim y (t i) := by
  have w := l.root_w
  rcases Nat.lt_or_ge i Q.root with e|e
  · rw [move_lt e,old (by omega : i < Q.n)]
    by_cases k : x = y
    · rw [k]
    have pre := d.pre (show i < a by have := v.flip k;omega)
    cases x <;> cases y <;> simp [Model.dim,shade,pre]
  rw [move_ge e,copy (by omega : Q.n ≤ i+Q.w),Nat.add_sub_cancel]

theorem at_seam (l : Q.Live) :
    painting M Q t x y Q.n = M.dim y (t Q.root) := by
  have w := l.root_w
  rw [copy (Nat.le_refl _),show Q.n-Q.w = Q.root by omega]

theorem seam_ok (d : Label M Q a t) (l : Q.Live) (v : Plan Q a b x y) :
    M.ok (painting M Q t x y Q.n) (painting M Q t x y ∘ Q.turn.p Q.n) := by
  have e := l.lt
  have f := d.good l.pos (by omega) (.inl e)
  rw [at_seam l]
  by_cases m : r < Q.top
  · have u := d.good l.npos (Nat.le_refl _) (.inr m)
    have r1 : (t ∘ Q.p Q.n) Q.top = t Q.root := by rw [l.root_eq];rfl
    have r2 : t Q.root = M.pin → x ≠ y := by
      intro p
      have := (d.pin (Nat.le_of_lt e)).mp p
      exact v.early (by omega)
    have r3 : x ≠ y → t Q.root = M.pin ∨ M.erase (t Q.root) = t Q.root := by
      intro k
      rcases Nat.eq_or_lt_of_le (v.flip k) with h|h
      · exact .inl ((d.pin (Nat.le_of_lt e)).mpr h)
      exact .inr (d.pre h)
    apply M.read (M.join u f m Q.top_le r1 r2 r3)
    intro s _ _
    simp only [Function.comp_apply,l.turn_seam,Table.seam]
    split
    · rw [old (Q.lt l.npos s)]
    have p := Q.lt l.pos s
    rw [old (by omega : Q.p Q.root s < Q.n)]
    by_cases k : x = y
    · rw [k]
    have pre := d.pre (show Q.p Q.root s < a by have := v.flip k;omega)
    cases x <;> cases y <;> simp [Model.dim,shade,pre]
  apply M.read (M.darken f y)
  intro s rs _
  simp only [Function.comp_apply,l.turn_seam,Table.seam,if_neg (by omega : ¬s < Q.top)]
  have p := Q.lt l.pos s
  rw [old (by omega : Q.p Q.root s < Q.n)]
  by_cases k : x = y
  · rw [k]
  have pre := d.pre (show Q.p Q.root s < a by have := v.flip k;omega)
  cases x <;> cases y <;> simp [Model.dim,shade,pre]

theorem Label.turn (d : Label M Q a t) (l : Q.Live) (v : Plan Q a b x y) :
    Label M Q.turn b (painting M Q t x y) := by
  have w := l.root_w
  have e := l.lt
  have p := d.pos
  have g := d.lt
  have n := Q.turn_n
  have spec : (x = false ∧ b = a) ∨ (x = true ∧ b = a+Q.w ∧ Q.root ≤ a ∧ y = false) := by
    cases h : x
    · exact .inl ⟨rfl,v.base h⟩
    have m : Q.root ≤ a := by
      apply Nat.le_of_not_lt
      intro q
      have := (v.late q).1
      simp [h] at this
    have z := v.early m
    exact .inr ⟨rfl,v.next h,m,by
      rw [h] at z
      cases y
      · rfl
      exact (z rfl).elim⟩
  refine ⟨by rw [old l.npos,d.zero,M.dim_zero],by omega,by omega,?_,?_,?_⟩
  · intro i hi
    rcases spec with ⟨f,rfl⟩|⟨f,rfl,_,k⟩
    · rw [old (by omega : i < Q.n),f]
      exact d.pre hi
    rcases Nat.lt_or_ge i Q.n with step|step
    · rw [old step,f]
      exact M.fixed _
    rw [copy step,k]
    exact d.pre (by omega : i-Q.w < a)
  · intro i hi
    rcases Nat.lt_or_ge i Q.n with step|step
    · rw [old step]
      rcases spec with ⟨f,rfl⟩|⟨f,rfl,_,k⟩
      · rw [f]
        exact d.pin (by omega)
      rw [f]
      exact iff_of_false (M.fresh _) (by omega)
    rw [copy step]
    have eq := d.pin (by omega : i-Q.w ≤ Q.n)
    rcases spec with ⟨f,rfl⟩|⟨f,rfl,_,k⟩
    · cases hy : y
      · have lt : b < Q.root := by
          apply Nat.lt_of_not_ge
          intro o
          exact v.early o (f.trans hy.symm)
        exact eq.trans (by omega)
      exact iff_of_false (M.fresh _) (by omega)
    rw [k]
    exact eq.trans (by omega)
  intro i pi hi used
  rcases Nat.lt_trichotomy i Q.n with before|same|after
  · rw [old before]
    apply M.read (M.darken (d.good pi (by omega) (.inl before)) x)
    intro s _ _
    simp only [Function.comp_apply,turn_old before,old (Nat.lt_trans (Q.lt pi s) before)]
  · rw [same];exact seam_ok d l v
  let j := i-Q.w
  have hj : Q.root < j := by unfold j;omega
  have q : j ≤ Q.n := by unfold j;omega
  have ij : i = j+Q.w := by unfold j;omega
  have cu : j < Q.n ∨ r < Q.top := by
    rw [l.turn_top] at used
    omega
  rw [copy (Nat.le_of_lt after)]
  apply M.read (M.darken (d.good (by omega : 0 < j) q cu) y)
  intro s _ _
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,ij,l.turn_copy hj q,at_move d l v]

end BM.Table.Free.Guard
