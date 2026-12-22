import SCGTrim

/-! Three explicit coordinates, with conversion to the project's raw array. -/
namespace SCG
open YesMetaZFC.BMS

structure Col where
  d : ℕ
  q : ℕ
  t : ℕ
  deriving Repr, DecidableEq, Inhabited

def Col.vec (c : Col) := [c.d,c.q,c.t]
abbrev Word := List Col
def rows (A : Word) : BMSArray := A.map Col.vec
def pack (A : Word) : BMSArray := trimZeroRows (rows A)
def cell (A : Word) (i : ℕ) := A[i]?.getD default

namespace Raw
variable {A B C W : Word} {c v : Col} {d p i j k r m n : ℕ}

@[simp] theorem rows_nil : rows [] = [] := rfl
@[simp] theorem rows_cons : rows (c :: A) = c.vec :: rows A := rfl
@[simp] theorem rows_append : rows (A ++ B) = rows A ++ rows B := List.map_append
@[simp] theorem length_rows : (rows A).length = A.length := List.length_map _
@[simp] theorem length_pack : (pack A).length = A.length := by simp [pack,length_trimZeroRows]
theorem urows (A : Word) : UniformHeight 3 (rows A) := by
  intro v h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem cell_eq (h : i < A.length) : cell A i = A[i] := by simp [cell,h]
theorem cell_mem (h : i < A.length) : cell A i ∈ A := by rw [cell_eq h]; exact List.getElem_mem _
theorem cell_app_left (l : i < A.length) : cell (A ++ B) i = cell A i := by
  simp only [cell,List.getElem?_append_left l]
theorem cell_app_right (l : A.length ≤ i) : cell (A ++ B) i = cell B (i-A.length) := by
  simp only [cell,List.getElem?_append_right l]
@[simp] theorem cell_at : cell (A ++ c :: B) A.length = c := by
  rw [cell_app_right le_rfl,Nat.sub_self]; rfl
@[simp] theorem cell_zero : cell (c :: A) 0 = c := rfl
@[simp] theorem cell_succ : cell (c :: A) (i+1) = cell A i := rfl
@[simp] theorem cell_offset : cell (A ++ B) (A.length+i) = cell B i := by
  rw [cell_app_right (by omega),Nat.add_sub_cancel_left]
theorem cell_split (l : i < A.length) :
    ∃ L R : Word, A = L ++ cell A i :: R ∧ L.length = i := by
  refine ⟨A.take i,A.drop (i+1),?_,by simp [min_eq_left l.le]⟩
  rw [cell_eq l,← List.drop_eq_getElem_cons l,List.take_append_drop]

theorem row_entry (l : i < A.length) (r : ℕ) :
    entry? (rows A) i r = (cell A i).vec[r]? := by
  simp [entry?,rows,cell,l]
theorem row_d (l : i < A.length) : entry? (rows A) i 0 = some (cell A i).d := row_entry l _
theorem row_q (l : i < A.length) : entry? (rows A) i 1 = some (cell A i).q := row_entry l _
theorem row_t (l : i < A.length) : entry? (rows A) i 2 = some (cell A i).t := row_entry l _

theorem el_d (a : i < A.length) (b : j < A.length) :
    entryLess (rows A) 0 i j = true ↔ (cell A i).d < (cell A j).d := by
  simp [entryLess,row_d a,row_d b]

theorem el_q (a : i < A.length) (b : j < A.length) :
    entryLess (rows A) 1 i j = true ↔ (cell A i).q < (cell A j).q := by
  simp [entryLess,row_q a,row_q b]

theorem el_t (a : i < A.length) (b : j < A.length) :
    entryLess (rows A) 2 i j = true ↔ (cell A i).t < (cell A j).t := by
  simp [entryLess,row_t a,row_t b]

abbrev Anc (A : Word) (i j : ℕ) := isAncestor (rows A) 0 i j = true
abbrev AncQ (A : Word) (i j : ℕ) := isAncestor (rows A) 1 i j = true

theorem anc_iff (l : j < A.length) :
    Anc A i j ↔ i < j ∧ ∀ k, i < k → k ≤ j → (cell A i).d < (cell A k).d := by
  rw [Anc,isAncestor_iff_ancestorBelow_and_recordMinimum (by simpa using l)
    (fun k m => exists_entry_of_uniformHeight (urows A) m (by decide))]
  constructor
  · rintro ⟨e,_,g,f⟩
    refine ⟨e,fun k a b => ?_⟩
    rcases b.lt_or_eq with r|rfl
    · exact (el_d (e.trans l) (r.trans l)).mp (f k a r (fun _ v => (Nat.not_lt_zero _ v).elim))
    exact (el_d (e.trans l) l).mp g
  rintro ⟨e,f⟩
  exact ⟨e,fun _ v => (Nat.not_lt_zero _ v).elim,(el_d (e.trans l) l).mpr (f j e le_rfl),
    fun k a b _ => (el_d (e.trans l) (b.trans l)).mpr (f k a b.le)⟩

theorem ancq_lt (h : AncQ A i j) (l : j < A.length) : (cell A i).q < (cell A j).q := by
  obtain ⟨u,v,a,b,g⟩ := ancestor_entries_lt h
  rw [row_q ((isAncestor_lt h).trans l)] at a
  rw [row_q l] at b
  rwa [Option.some.inj a,Option.some.inj b]

theorem ancq_between (h : AncQ A i j) (l : j < A.length) (m : Anc A k j) (u : i < k) :
    (cell A i).q < (cell A k).q := by
  have a := (isAncestor_lt h).trans l
  have b := isAncestor_lt m
  have d : AncestorBelow (rows A) 1 k j := by
    intro r hr
    obtain rfl : r = 0 := by omega
    exact m
  have s := (isAncestor_iff_ancestorBelow_and_recordMinimum (array := rows A)
    (row := 1) (by simpa using l) (fun _ e =>
      exists_entry_of_uniformHeight (urows A) e (by decide))).mp h
  exact (el_q a (b.trans l)).mp (s.2.2.2 k u b d)

theorem parent_depth (l : j < A.length) (u : i < j)
    (r : (cell A i).d < (cell A j).d)
    (g : ∀ k, i < k → k < j → (cell A j).d ≤ (cell A k).d) :
    parent 0 (rows A) j = some i := by
  refine parent_eq_some_iff.mpr ⟨by simpa, u,(el_d (u.trans l) l).mpr r,?_⟩
  intro k h w
  exact le_of_not_gt fun v => (g k v h).not_gt ((el_d (h.trans l) l).mp w)

theorem parent_level (l : j < A.length) (u : Anc A i j)
    (r : (cell A i).q < (cell A j).q)
    (g : ∀ k, i < k → Anc A k j → (cell A j).q ≤ (cell A k).q) :
    parent 1 (rows A) j = some i := by
  have m := isAncestor_lt u
  refine parent_eq_some_iff.mpr ⟨by simpa,m,?_,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨u,(el_q (m.trans l) l).mpr r⟩
  intro k h w
  have e := Bool.and_eq_true_iff.mp w
  exact le_of_not_gt fun v => (g k v e.1).not_gt ((el_q (h.trans l) l).mp e.2)

theorem parent_flag (l : j < A.length) (u : parent 1 (rows A) j = some i)
    (r : (cell A i).t < (cell A j).t) : parent 2 (rows A) j = some i := by
  have m := parent_some_lt u
  refine parent_eq_some_iff.mpr ⟨by simpa,m,?_,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨direct_parent_isAncestor u,(el_t (m.trans l) l).mpr r⟩
  intro k _ w
  exact ancestor_le_parent u (Bool.and_eq_true_iff.mp w).1

theorem parent_none (l : j < A.length) (g : (cell A j).vec[r]?.getD 0 = 0) :
    parent r (rows A) j = none := by
  cases e : parent r (rows A) j with
  | none => rfl
  | some i =>
    obtain ⟨u,v,_,b,m⟩ := parent_some_entry_lt e
    rw [row_entry l] at b
    rw [b,Option.getD_some] at g
    omega

end Raw
end SCG
