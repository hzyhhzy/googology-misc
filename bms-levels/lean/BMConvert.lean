import BMInput
/-! The finite-column interface permits omitted trailing zeroes. -/
namespace BM.Table
set_option autoImplicit false
variable {h n m i j k W : Nat} {P Q X Y O U V : Table h} {sparse fixed : Bool}
variable {f : Nat → Nat → Nat}
variable {fmt out : Format} {method : Method} {A : List (List Nat)}


def convertWith (r : Nonempty (Rank h)) (method : Method)
    (fmt : Format) (n : Nat) (f : Nat → Nat → Nat) : Option (Table h) :=
  match e : readInput fmt h n f with
  | none => none
  | some P => some (normalizeWith r P (input_read.mp e).ordinary method)

def cells (A : List (List Nat)) (i j : Nat) := (A.getD (i-1) []).getD (j-1) 0

def height (A : List (List Nat)) := A.foldr (fun col h => max col.length h) 1

def display (P : Table h) (out : Format := .numbers) := cols (h := h) P.n (P.view out)

theorem height_pos (A : List (List Nat)) : 0 < height A := by
  induction A with
  | nil => exact Nat.one_pos
  | cons a l ih => exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)

theorem height_ge {a : List Nat} (e : a ∈ A) : a.length ≤ height A := by
  induction A with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp e with h|h
    · subst b;exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem write_len (P : Table h) (out : Format) : (P.display out).length = P.n := by
  simp [display,cols]

theorem height_fixed (hh : 0 < h) (cols : ∀ a, a ∈ A → a.length = h) :
    height A ≤ h ∧ (0 < A.length → height A = h) := by
  induction A with
  | nil => exact ⟨hh,by simp⟩
  | cons a l ih =>
    have k := (ih (fun b hb => cols b (by simp [hb]))).1
    have hs := cols a (by simp)
    change max a.length (height l) ≤ h ∧ (0 < (a::l).length → max a.length (height l) = h)
    omega

theorem display_height (P : Table h) (out : Format) (hh : 0 < h) (hn : 0 < P.n) :
    height (P.display out) = h := by
  apply (height_fixed hh _).2
  · rw [write_len];exact hn
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  simp

theorem write_cell (P : Table h) (out : Format) (hi : 0 < i) (hi' : i ≤ P.n)
    (hj : 0 < j) (hj' : j ≤ h) :
    cells (P.display out) i j = P.view out i j := by
  have x : i-1 < P.n := by omega
  have y : j-1 < h := by omega
  simp [cells,display,cols,List.getD,x,y,
    Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

theorem Ordinary.read_write (o : P.Ordinary) (hh : 0 < h) (hn : 0 < P.n) (out : Format) :
    readInput out h (P.display out).length (cells (P.display out)) = some P := by
  rw [write_len]
  exact input_read.mpr ⟨hh,hn,rfl,o,fun _ h h' _ k k' => P.write_cell out h h' k k'⟩

theorem convertWith_iff [R : Rank h] (r : Nonempty (Rank h)) :
    convertWith r method fmt n f = some Q ↔
      ∃ P, Input fmt n f P ∧ Normal P Q := by
  unfold convertWith
  split
  · rename_i e
    constructor
    · intro q;contradiction
    rintro ⟨P,read,_⟩
    rw [input_read.mpr read] at e;contradiction
  rename_i P e
  have read := input_read.mp e
  have ok := normalizeWith_correct r read.ordinary method
  rw [Option.some.injEq]
  constructor
  · rintro rfl;exact ⟨P,read,ok⟩
  rintro ⟨X,s,v⟩
  rw [←read.unique s] at v
  exact ok.unique v

theorem convertWith_accept (r : Nonempty (Rank h)) :
    (convertWith r method fmt n f).isSome = true ↔ ∃ P : Table h, Input fmt n f P := by
  unfold convertWith
  split
  · rename_i e
    constructor
    · intro q;contradiction
    rintro ⟨P,z⟩
    rw [input_read.mpr z] at e;contradiction
  rename_i P e
  exact ⟨fun _ => ⟨P,input_read.mp e⟩,fun _ => rfl⟩

end BM.Table
