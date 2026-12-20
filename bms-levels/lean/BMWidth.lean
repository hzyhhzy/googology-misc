import BMBitCount
/-! The sharp input-dependent bound for each iteration after preparation. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q n : Nat}
  {P Q U V A B C G X Y Z O : Table h}
  {c : Nat → Nat} {F H J : Nat → Prop} {L : Nat → Nat → Prop}


theorem width_mono (O : Table h) (hx : x ≤ y) : O.widthSum x ≤ O.widthSum y := by
  induction hx with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [widthSum];exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem serial_before (lt : x < y) (hx : 0 < x) (O : Table h) (F H : Nat → Prop) :
    O.serial x F < O.serial y H := by
  have h := Nat.lt_of_lt_of_le (serial_lt hx O F) (O.width_mono (Nat.le_sub_one_of_lt lt))
  unfold serial at *
  omega

theorem Labels.no_repeat (w : Labels O P c L) (hi : 0 < i) (lt : i < j) (hj : j ≤ P.n) :
    O.serial (c i) (L i) ≠ O.serial (c j) (L j) := by
  intro eq
  have oi := Nat.le_trans (Nat.le_of_lt lt) hj
  have pi := w.pos hi oi
  have pj := w.pos (Nat.lt_trans hi lt) hj
  rcases Nat.lt_trichotomy (c i) (c j) with h|h|h
  · exact Nat.ne_of_lt (serial_before h pi O _ _) eq
  · have same : Label O (c j) (L i) := by rw [←h];exact w.valid oi
    rw [h,serial,serial] at eq
    exact w.distinct lt hj ((w.valid hj).equal same pj (Nat.add_left_cancel eq).symm)
  exact Nat.ne_of_lt (serial_before h pj O _ _) eq.symm

theorem counted (f : Nat → Nat) (less : ∀ i, 0 < i → i ≤ n → f i < m)
    (apart : ∀ i j, 0 < i → i < j → j ≤ n → f i ≠ f j) : n ≤ m := by
  have packed : ∃ xs : List Nat, xs.Nodup ∧ xs.length = n ∧
      ∀ ⦃x⦄, x ∈ xs → ∃ i, 0 < i ∧ i ≤ n ∧ f i = x := by
    induction n with
    | zero => exact ⟨[],by simp⟩
    | succ n ih =>
      obtain ⟨xs,nd,len,mem⟩ := ih (fun _ h h' => less _ h (by omega))
        (fun _ _ h h' k => apart _ _ h h' (by omega))
      refine ⟨f (n+1) :: xs,List.nodup_cons.mpr ⟨?_,nd⟩,by simp [len],?_⟩
      · intro hit
        obtain ⟨i,p,l,eq⟩ := mem hit
        exact apart i _ p (by omega) (Nat.le_refl _) eq
      intro x hx
      rcases List.mem_cons.mp hx with e|hit
      · exact ⟨_,Nat.succ_pos n,Nat.le_refl _,e.symm⟩
      obtain ⟨i,p,l,eq⟩ := mem hit
      exact ⟨i,p,by omega,eq⟩
  obtain ⟨xs,nd,len,mem⟩ := packed
  have sub : xs ⊆ List.range m := by
    intro x hx
    obtain ⟨i,p,l,rfl⟩ := mem hx
    exact List.mem_range.mpr (less i p l)
  have h := nd.length_le_of_subset sub
  rwa [len,List.length_range] at h

theorem Labels.bound (w : Labels O P c L) : P.n ≤ O.widthBound := by
  apply counted (fun i => O.serial (c i) (L i)) _
    (fun _ _ h e l => w.no_repeat h e l)
  intro i hi hv
  exact Nat.lt_of_lt_of_le (serial_lt (w.pos hi hv) _ _) (O.width_mono (w.valid hv).bound)

theorem depth_small (P : Table h) (i r : Nat) : P.depth i r ≤ i-1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : P.p i r = 0
    · rw [depth_zero h];omega
    have l := P.lt_of_ne h
    rw [depth_next h]
    have := ih _ l;omega

theorem width_power (P : Table h) (i : Nat) : P.widthSum i ≤ 2^(i-1) := by
  induction i with
  | zero => simp [widthSum]
  | succ i ih =>
    rw [widthSum]
    have d := P.depth_small (i+1) 1
    by_cases h : i = 0
    · subst i
      rw [show P.depth (0+1) 1 = 0 by omega]
      simp [widthSum]
    have hv : 2^(P.depth (i+1) 1-1) ≤ 2^(i-1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [show i+1-1=(i-1)+1 by omega,Nat.pow_succ]
    omega

theorem widthBound_le (P : Table h) : P.widthBound ≤ 2^(P.n-1) := P.width_power _

end BM.Table
