import BMPrepPass
/-!
One pair can require at most one split. A highest incoming edge has
a source which cannot witness any of those pairs.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

theorem Pair.no_path (d : Pair P r i y) (mp : P.Marked) (hr : r < s) :
    ¬ Chain P s y i := by
  intro c
  have e := (mp.mono d.le c hr).next (Nat.ne_of_gt d.lt)
  have z := e.le
  rw [← d.eq] at z
  exact Nat.not_lt_of_le z (P.lt d.pos _)

theorem Pair.unique_row (d : Pair P r i y) (c : Pair P s i y) (mp : P.Marked) : r = s := by
  rcases Nat.lt_trichotomy r s with h|h|h
  · exact False.elim (d.no_path mp h c.path)
  · exact h
  exact False.elim (c.no_path mp h d.path)

theorem passCount_le (P : Table h) (sparse : Bool) (a k : Nat) :
    P.passCount sparse a k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [passCount]
    cases P.scheduled sparse a (k+1) <;> simp <;> omega

theorem pass_list (mp : P.Marked) (a k : Nat) : ∃ xs : List Nat,
    xs.length = P.passCount true a k + (a+1) ∧ xs.Nodup ∧
    ∀ ⦃y⦄, y ∈ xs → y ≤ a ∨ ∃ r, r ≤ k ∧ Pair P r a y := by
  induction k with
  | zero =>
    exact ⟨List.range (a+1),by simp [passCount],List.nodup_range,
      fun _ hy => .inl (Nat.le_of_lt_succ (List.mem_range.mp hy))⟩
  | succ k ih =>
    obtain ⟨xs,len,nd,mem⟩ := ih
    rw [passCount]
    by_cases hr : P.Risk a (k+1)
    · have d := partner_spec (risk_iff.mpr hr)
      refine ⟨P.partner a (k+1) :: xs,by simp [len,scheduled,hr];omega,
        List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · intro hy
        rcases mem hy with e|⟨r,hr,z⟩
        · exact Nat.not_le_of_lt d.lt e
        have := d.unique_row z mp;omega
      intro y hy
      rcases List.mem_cons.mp hy with rfl|x
      · exact .inr ⟨_,Nat.le_refl _,d⟩
      rcases mem x with e|⟨r,hr,z⟩
      · exact .inl e
      exact .inr ⟨_,by omega,z⟩
    refine ⟨xs,by simp [len,scheduled,hr],nd,?_⟩
    intro y hy
    rcases mem hy with e|⟨r,hr,z⟩
    · exact .inl e
    exact .inr ⟨_,by omega,z⟩

theorem pass_sparse (mp : P.Marked) (ha : 0 < a) :
    P.passCount true a (P.incoming a-2) ≤ P.n-a-1 := by
  by_cases h1 : P.incoming a ≤ 2
  · have := P.passCount_le true a (P.incoming a-2)
    omega
  obtain ⟨x,hx,hx',e⟩ := incoming_of_edge ha (show 0 < P.incoming a by omega)
  obtain ⟨xs,len,nd,mem⟩ := pass_list mp a (P.incoming a-2)
  have no : x ∉ xs := by
    intro ex
    rcases mem ex with z|⟨r,hr,d⟩
    · omega
    exact d.no_path mp (by omega : r < P.incoming a) (by have c := Chain.one P (P.incoming a) x; rw [e] at c;exact c)
  have z := List.nodup_cons.mpr ⟨no,nd⟩
  have sub : x :: xs ⊆ List.range (P.n+1) := by
    intro y hy
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hy with rfl|z
    · omega
    rcases mem z with h|⟨_,_,d⟩
    · omega
    exact Nat.lt_succ_of_le d.le
  have := z.length_le_of_subset sub
  rw [List.length_cons,List.length_range,len] at this
  omega

def prepCount (P : Table h) (sparse : Bool) : Nat → Nat
  | 0 => 0
  | a+1 => prepCount P sparse a + P.passCount sparse (a+1) (P.incoming (a+1)-2)

theorem prepCount_le (P : Table h) (sparse : Bool) (k : Nat) :
    P.prepCount sparse k ≤ k*(h-2) := by
  induction k with
  | zero => simp [prepCount]
  | succ k ih =>
    rw [prepCount,Nat.succ_mul]
    have := P.incoming_le (k+1)
    have := P.passCount_le sparse (k+1) (P.incoming (k+1)-2)
    omega

theorem prep_sparse_aux (mp : P.Marked) (hk : k ≤ P.n-1) :
    2 * P.prepCount true k + k*(k+1) ≤ 2 * (k*(P.n-1)) := by
  induction k with
  | zero => simp [prepCount]
  | succ k ih =>
    have := ih (by omega)
    have := pass_sparse mp (show 0 < k+1 by omega)
    rw [prepCount,Nat.succ_mul k (k+1+1),Nat.succ_mul k (P.n-1),Nat.mul_succ k (k+1)]
    omega

theorem prep_sparse (mp : P.Marked) :
    P.n-1 + P.prepCount true (P.n-1) ≤ P.n*(P.n-1)/2 := by
  have z := prep_sparse_aux mp (Nat.le_refl _)
  by_cases e : P.n = 0
  · simp [e,prepCount]
  have hs : (P.n-1).succ = P.n := by omega
  rw [Nat.mul_succ] at z
  have w := Nat.succ_mul (P.n-1) (P.n-1)
  rw [hs] at w
  omega

end BM.Table
