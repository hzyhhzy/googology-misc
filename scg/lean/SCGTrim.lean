import Z2BM4.Source.Foundation.BMS.Decomposition
import Mathlib.SetTheory.Ordinal.Basic

/-! Expansion does not depend on the number of trailing all-zero rows.
This permits calculating the three-row forest representation without
separate cases for matrices whose last nonzero row disappeared. -/
namespace SCG.Raw
open YesMetaZFC.BMS YesMetaZFC.BMS.ExpansionContext

variable {A B C : BMSArray} {h i j k r m n : ℕ} {c v : List ℕ}

def short (h : ℕ) (A : BMSArray) : BMSArray := A.map (fun c => c.take h)
def Bound (h : ℕ) (A : BMSArray) := ∀ c ∈ A, supportHeight c ≤ h

theorem bound_trim (A : BMSArray) : Bound (trimHeight A) A :=
  fun _ hx => supportHeight_le_trimHeight_of_mem hx

theorem support_of_above (g : ∀ i, h ≤ i → ∀ u, c[i]? = some u → u = 0) :
    supportHeight c ≤ h := by
  induction c generalizing h with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [supportHeight_cons_l]
    cases h with
    | zero =>
      have e := g 0 le_rfl a rfl
      have t0 := ih (h := 0) (fun i _ u l => g (i+1) (Nat.zero_le _) u l)
      simp [e, Nat.eq_zero_of_le_zero t0]
    | succ h =>
      have m := ih (h := h) (fun i k u l => g (i+1) (Nat.succ_le_succ k) u l)
      split_ifs <;> omega

theorem fold_short (b : Bound h A) (n : ℕ) :
    (short h A).foldl (fun m c => max m (supportHeight c)) n =
    A.foldl (fun m c => max m (supportHeight c)) n := by
  induction A generalizing n with
  | nil => rfl
  | cons a t ih =>
    simp only [short,List.map_cons,List.foldl_cons]
    rw [supportHeight_take_of_le _ _ (b a (List.mem_cons_self))]
    exact ih (fun _ w => b _ (List.mem_cons_of_mem _ w)) _

theorem fold_le (b : Bound h A) (hn : n ≤ h) :
    A.foldl (fun m c => max m (supportHeight c)) n ≤ h := by
  induction A generalizing n with
  | nil => exact hn
  | cons a t ih =>
    exact ih (fun _ w => b _ (List.mem_cons_of_mem _ w)) (max_le hn (b a List.mem_cons_self))

theorem Bound.trim (b : Bound h A) : trimZeroRows (short h A) = trimZeroRows A := by
  have e : trimHeight (short h A) = trimHeight A := fold_short b _
  have l : trimHeight A ≤ h := fold_le b (Nat.zero_le _)
  unfold trimZeroRows
  rw [e]
  simp [short,List.map_map,Function.comp_def,List.take_take,min_eq_left l]

theorem Bound.append (x : Bound h A) (y : Bound h B) : Bound h (A ++ B) := by
  intro c l
  exact (List.mem_append.mp l).elim (x c) (y c)

theorem Bound.copy (b : Bound h B) (l : m < h) :
    Bound h (copyBlock A B m i n v) := by
  intro c hc
  rw [copyBlock,List.mem_mapIdx] at hc
  obtain ⟨j,g,rfl⟩ := hc
  apply support_of_above
  intro r u d w
  rw [List.getElem?_mapIdx] at w
  have f : ascending A m i j r = false := by
    simp [ascending,not_lt.mpr (l.le.trans u)]
  simp only [f,Bool.false_eq_true, ↓reduceIte] at w
  rw [show (fun value : ℕ => value) = id from rfl, Option.map_id_fun] at w
  by_contra ne
  have h' := row_lt_supportHeight_of_getElem?_eq_some _ _ _ w ne
  exact (u.trans_lt h').not_ge (b _ (List.getElem_mem g))

theorem short_copy :
    copyBlock (trimZeroRows A) (short (trimHeight A) B) m i n (v.take (trimHeight A)) =
      short (trimHeight A) (copyBlock A B m i n v) := by
  apply List.ext_getElem?
  intro j
  rw [getElem?_copyBlock_eq_copiedValue,short,List.getElem?_map,
    short,List.getElem?_map,getElem?_copyBlock_eq_copiedValue]
  cases e : B[j]? with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    congr 1
    apply List.ext_getElem?
    intro r
    rw [List.getElem?_mapIdx,List.getElem?_take,List.getElem?_take,List.getElem?_mapIdx]
    by_cases g : r < trimHeight A
    · have a : ascending (trimZeroRows A) m i j r = ascending A m i j r := by
        simp only [ascending,isAncestor_trimZeroRows_of_lt A g]
      have b : ((List.head? (B.map (fun x => x.take (trimHeight A)))).getD [])[r]? =
          ((List.head? B).getD [])[r]? := by
        cases B with
        | nil => rfl
        | cons => simp [g]
      simp only [copiedValue,a,g,List.getElem?_take,b,↓reduceIte]
    simp [g]

theorem parent_lt_height (e : parent r A j = some i) : r < trimHeight A := by
  obtain ⟨a,b,_,h,l⟩ := parent_some_entry_lt e
  exact row_lt_trimHeight_of_entry?_eq_some_of_ne_zero h (by omega)

theorem parent_trim_any (A : BMSArray) (j r : ℕ) :
    parent r (trimZeroRows A) j = parent r A j := by
  rcases lt_or_ge r (trimHeight A) with l|l
  · exact parent_trimZeroRows_of_lt A l _
  rw [parent_trimZeroRows_eq_none_of_le _ l]
  cases e : parent r A j with
  | none => rfl
  | some i => exact (l.not_gt (parent_lt_height e)).elim

theorem maximal_trim (A : BMSArray) : maximalParentRow (trimZeroRows A) = maximalParentRow A := by
  unfold maximalParentRow
  rw [length_trimZeroRows]
  cases e : A.length with
  | zero => rfl
  | succ j =>
    have u : j < A.length := by omega
    have g : (trimZeroRows A)[j]? = some (A[j].take (trimHeight A)) := by
      simp [trimZeroRows,u]
    simp only [g,List.getElem?_eq_getElem u,Option.map_some,Option.getD_some,
      List.length_take,parent_trim_any]
    let test := fun r => (parent r A j).isSome
    have f : ∀ d, greatestBelow? (min (trimHeight A) d) test = greatestBelow? d test := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rcases lt_or_ge d (trimHeight A) with b|b
        · rw [min_eq_right b]
        rw [min_eq_left (b.trans (Nat.le_succ _)),greatestBelow?]
        have eq : test d = false := by
          unfold test
          cases m : parent d A j with
          | none => rfl
          | some i => exact (b.not_gt (parent_lt_height m)).elim
        rw [eq,if_neg Bool.false_ne_true,← ih,min_eq_left b]
    exact f _


theorem Bound.many (b : Bound h B) (l : m < h) (ns : List ℕ) :
    Bound h (ns.flatMap fun n => copyBlock A B m i n v) := by
  intro c hc
  obtain ⟨n,_,q⟩ := List.mem_flatMap.mp hc
  exact b.copy l _ q

theorem trim_copies (l : m < trimHeight A) (p : Bound (trimHeight A) C)
    (b : Bound (trimHeight A) B) (ns : List ℕ) :
    trimZeroRows (short (trimHeight A) C ++ ns.flatMap fun n =>
      copyBlock (trimZeroRows A) (short (trimHeight A) B) m i n (v.take (trimHeight A))) =
    trimZeroRows (C ++ ns.flatMap fun n => copyBlock A B m i n v) := by
  simp only [short_copy]
  rw [← (p.append (b.many l ns (A := A) (i := i) (v := v))).trim]
  simp only [short,List.map_append,List.map_flatMap]

theorem expand_trim (A : BMSArray) (n : ℕ) :
    expand (trimZeroRows A) n = expand A n := by
  unfold expand expandRaw
  rw [length_trimZeroRows,maximal_trim]
  cases e : A.length with
  | zero => rfl
  | succ j =>
    cases k : maximalParentRow A with
    | none => exact trimZeroRows_take_trimZeroRows A j
    | some m =>
      simp only [parent_trim_any]
      cases w : parent m A j with
      | none => exact trimZeroRows_take_trimZeroRows A j
      | some i =>
        have p : Bound (trimHeight A) (A.take i) :=
          fun _ g => bound_trim _ _ (List.mem_of_mem_take g)
        have b : Bound (trimHeight A) (slice A i (j-i)) :=
          fun _ g => bound_trim _ _ (List.mem_of_mem_drop (List.mem_of_mem_take g))
        have d : (trimZeroRows A)[j]?.getD [] = (A[j]?.getD []).take (trimHeight A) := by
          simp [trimZeroRows,show j < A.length by omega]
        have t : (trimZeroRows A).take i = short (trimHeight A) (A.take i) := List.map_take.symm
        have u : slice (trimZeroRows A) i (j-i) =
            short (trimHeight A) (slice A i (j-i)) := by
          simp only [slice,trimZeroRows,short,List.map_take,List.map_drop]
        simp only [d,t,u]
        exact trim_copies (parent_lt_height w) p b _

#print axioms expand_trim

end SCG.Raw
