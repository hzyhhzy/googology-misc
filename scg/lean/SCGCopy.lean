import SCGCols

namespace SCG.Raw
open YesMetaZFC.BMS YesMetaZFC.BMS.ExpansionContext
variable {A B C W : Word} {c v : Col} {d p i j k r m n : ℕ}

def site (A B : Word) (c v : Col) := A ++ c :: (B ++ [v])
def tip (A B : Word) := A.length + (B.length+1)

@[simp] theorem site_len : (site A B c v).length = tip A B + 1 := by
  simp [site,tip,Nat.add_assoc]

theorem site_eq : site A B c v = (A ++ c :: B) ++ [v] := by simp [site]
theorem tip_lt : tip A B < (site A B c v).length := by simp
theorem anchor_lt : A.length < tip A B := by unfold tip; omega
theorem site_start : cell (site A B c v) A.length = c := cell_at
theorem site_end : cell (site A B c v) (tip A B) = v := by
  unfold site tip
  rw [cell_offset,cell_succ,cell_at]

theorem site_mid (h : i < B.length) :
    cell (site A B c v) (A.length+(i+1)) = cell B i := by
  rw [site,cell_offset,cell_succ,cell_app_left h]

theorem site_mid_mem (l : A.length < j) (u : j < tip A B) : cell (site A B c v) j ∈ B := by
  unfold tip at u
  have e : j = A.length+(j-A.length-1+1) := by omega
  rw [e,site_mid (by omega)]
  exact cell_mem (by omega)

theorem eq_raw_cut (L M : BMSArray) (v : List ℕ) :
    (L ++ M ++ [v]).take L.length = L ∧
    slice (L ++ M ++ [v]) L.length ((L.length+M.length)-L.length) = M := by
  rw [List.append_assoc,slice,List.take_left,List.drop_left,Nat.add_sub_cancel_left,List.take_left]
  exact ⟨rfl,rfl⟩

def Active (A B : Word) (c v : Col) (m : ℕ) :=
  parent m (rows (site A B c v)) (tip A B) = some A.length ∧ m < 3 ∧
    ∀ r, m < r → r < 3 → parent r (rows (site A B c v)) (tip A B) = none

theorem raw_last : (rows (site A B c v))[tip A B]? = some v.vec := by
  rw [site_eq,rows_append,rows_cons,rows_nil]
  have e : tip A B = (rows (A ++ c :: B)).length := by simp [tip]
  rw [e,List.getElem?_concat_length]

theorem Active.maximal (h : Active A B c v m) :
    maximalParentRow (rows (site A B c v)) = some m := by
  unfold maximalParentRow
  rw [length_rows,site_len]
  simp only [raw_last,Option.map_some,Option.getD_some]
  apply greatestBelow?_eq_some_iff.mpr
  refine ⟨h.2.1,by rw [h.1]; rfl,?_⟩
  intro r l g
  by_contra! u
  rw [h.2.2 _ u l] at g
  contradiction

theorem Active.result (h : Active A B c v m) (n : ℕ) :
    expand (pack (site A B c v)) n =
      trimZeroRows (rows A ++ (List.range (n+1)).flatMap fun k =>
        copyBlock (rows (site A B c v)) (rows (c :: B)) m A.length k v.vec) := by
  rw [pack,expand_trim]
  unfold expand expandRaw
  rw [length_rows,site_len]
  have E : rows (site A B c v) = rows A ++ rows (c :: B) ++ [v.vec] := by
    rw [site_eq,rows_append,rows_append,rows_cons (c := v),rows_nil]
  have S := eq_raw_cut (rows A) (rows (c :: B)) v.vec
  rw [← E,length_rows,length_rows,List.length_cons] at S
  simp only [h.maximal,h.1,S.1,raw_last,Option.getD_some]
  rw [tip,S.2]

theorem erase_last (A : Word) (n : ℕ) : expand (pack (A ++ [⟨0,0,0⟩])) n = pack A := by
  rw [pack,expand_trim]
  let W := A ++ [Col.mk 0 0 0]
  have e : (rows W).length = A.length+1 := by simp [W]
  have h : ∀ r, parent r (rows W) A.length = none := by
    intro r
    apply parent_none (by simp [W])
    have f : cell W A.length = ⟨0,0,0⟩ := cell_at
    rw [f]
    rcases r with _|_|_|r <;> rfl
  have m : maximalParentRow (rows W) = none := by
    unfold maximalParentRow
    rw [e]
    exact greatestBelow?_eq_none_iff.mpr fun i _ => by rw [h]; rfl
  change expand (rows W) n = pack A
  unfold expand expandRaw
  rw [e]
  simp only [m]
  unfold W pack
  rw [rows_append,List.take_left' length_rows]

theorem rows_flatMap {α : Type} (l : List α) (f : α → Word) :
    rows (l.flatMap f) = l.flatMap (fun k => rows (f k)) := List.map_flatMap

theorem Active.parts (h : Active A B c v m) (n : ℕ) (D : ℕ → Word)
    (eq : ∀ k, copyBlock (rows (site A B c v)) (rows (c :: B)) m A.length k v.vec = rows (D k)) :
    expand (pack (site A B c v)) n = pack (A ++ (List.range (n+1)).flatMap D) := by
  rw [h.result,pack,rows_append,rows_flatMap]
  simp only [eq]

theorem copy_flat (A B : Word) (c v : Col) (k : ℕ) :
    copyBlock (rows (site A B c v)) (rows (c :: B)) 0 A.length k v.vec = rows (c :: B) := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_copyBlock_eq_copiedValue]
  cases e : (rows (c :: B))[i]? with
  | none => rfl
  | some l =>
    rw [Option.map_some]
    congr 1
    apply List.ext_getElem?
    intro r
    rw [List.getElem?_mapIdx]
    cases f : l[r]? <;> simp [copiedValue,ascending]

def raiseQ (A B : Word) (c v : Col) (m j : ℕ) :=
  ascending (rows (site A B c v)) m A.length j 1 = true

instance (A B : Word) (c v : Col) (m j : ℕ) : Decidable (raiseQ A B c v m j) :=
  inferInstanceAs (Decidable (_ = true))

def alter (A B : Word) (c v : Col) (m n i : ℕ) (b : Col) : Col :=
  ⟨b.d + n * (v.d-c.d),
   if raiseQ A B c v m i then b.q + n * (v.q-c.q) else b.q,b.t⟩

theorem copy_alter (u : m ≤ 2)
    (up : ∀ i, i < (c :: B).length →
      ascending (rows (site A B c v)) m A.length i 0 = true)
    (n : ℕ) :
    copyBlock (rows (site A B c v)) (rows (c :: B)) m A.length n v.vec =
      rows ((c :: B).mapIdx (alter A B c v m n)) := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_copyBlock,rows,rows,rows,List.getElem?_map,List.getElem?_map,List.getElem?_mapIdx]
  cases g : (c :: B)[i]? with
  | none => rfl
  | some z =>
    have f := up i (List.getElem?_eq_some_iff.mp g).choose
    have a : ascending (rows (site A B c v)) m A.length i 2 = false := by
      simp [ascending,not_lt.mpr u]
    change _ = some (alter A B c v m n i z).vec
    simp only [Option.map_some]
    unfold rows at f a
    have h : ((c :: B).map Col.vec).head?.getD [] = c.vec := rfl
    simp only [h,Col.vec,List.mapIdx_cons,List.mapIdx_nil,alter,raiseQ,rows,
      Nat.zero_add,Nat.reduceAdd,a,f,↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ]
    rfl

end SCG.Raw
