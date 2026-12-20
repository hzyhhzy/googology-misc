import BMLevels

namespace BM.Table
set_option autoImplicit false
variable {h n i j r x y z : Nat} {P Q : Table h} {f g : Nat → Nat → Nat}

def Matches (P : Table h) (f : Nat → Nat → Nat) : Prop :=
  ∀ i, 0 < i → i ≤ P.n → ∀ r, 0 < r → r ≤ h → f i r = P.depth i r

def checkCells (h n : Nat) (f g : Nat → Nat → Nat) : Bool :=
  (List.range n).all fun i => (List.range h).all fun r => f (i+1) (r+1) == g (i+1) (r+1)

theorem checkCells_iff : checkCells h n f g = true ↔
    ∀ i, 0 < i → i ≤ n → ∀ r, 0 < r → r ≤ h → f i r = g i r := by
  simp only [checkCells, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro a i hi hn r hr hh
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    exact a i (by omega) r (by omega)
  intro a i hi r hr
  exact a _ (Nat.succ_pos _) hi _ (Nat.succ_pos _) hr

def same (P Q : Table h) : Bool := P.n == Q.n && checkCells h P.n P.p Q.p

@[simp] theorem same_iff : P.same Q = true ↔ P = Q := by
  rw [same,Bool.and_eq_true,beq_iff_eq,checkCells_iff]
  exact ⟨fun e => Table.ext e.1 e.2, by rintro rfl; simp⟩

instance : DecidableEq (Table h) := fun A B => decidable_of_iff (A.same B = true) same_iff

def ordinaryB (P : Table h) : Bool := (decode h P.n P.depth).same P

@[simp] theorem ordinaryB_iff : P.ordinaryB = true ↔ P.Ordinary := by
  rw [ordinaryB,same_iff,ordinary_iff_roundtrip]

instance : Decidable P.Ordinary := decidable_of_iff _ ordinaryB_iff

theorem Ordinary.depth_of_match (ho : P.Ordinary) (hf : P.Matches f) :
    Nearest P f := by
  refine ⟨ho.marked,?_,?_⟩
  · intro i r hr hp
    have hx := P.bound hr hp
    rw [hf i (by omega) hx.1 r hr hx.2.1,
      hf _ (Nat.pos_of_ne_zero hp) (by omega) r hr hx.2.1]
    exact ho.nearest.smaller hr hp
  intro i r y hi hr c hy
  have := c.le
  have := P.le i r
  rw [hf _ (by omega : 0 < i) hi _ (by omega) hr, hf _ (by omega : 0 < y) (by omega)
    _ (by omega) hr]
  exact ho.nearest.first hi hr c hy

theorem Ordinary.decode_of_match (ho : P.Ordinary) (hf : P.Matches f) :
    decode h P.n f = P := (decode_nearest h P.n f).unique (ho.depth_of_match hf) rfl

/-- Positive input levels must rise by exactly one from the selected parent.
There is no fallback that changes a skipped input level to its depth. -/
def Regular (P : Table h) (f : Nat → Nat → Nat) : Prop :=
  ∀ i, 0 < i → i ≤ P.n → ∀ r, 0 < r → r ≤ h →
    f i r = if P.p i r = 0 then 0 else f (P.p i r) r + 1

theorem regular_iff_matches : Regular P f ↔ P.Matches f := by
  constructor
  · intro hreg i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi hu r hr hh
      rw [hreg i hi hu r hr hh]
      by_cases hz : P.p i r = 0
      · rw [if_pos hz,depth_zero hz]
      have hl := P.lt hi r
      rw [if_neg hz,depth_next hz,ih _ hl (Nat.pos_of_ne_zero hz) (by omega) _ hr hh]
  intro hm i hi hu r hr hh
  rw [hm i hi hu r hr hh]
  by_cases hz : P.p i r = 0
  · rw [if_pos hz,depth_zero hz]
  have hl := P.lt hi r
  rw [if_neg hz,depth_next hz,hm _ (Nat.pos_of_ne_zero hz) (by omega) _ hr hh]

/-- The domain consists of finite nonempty rectangles with no skips.
The dimensions are carried explicitly. -/
def ValidNumbers (h n : Nat) (f : Nat → Nat → Nat) : Prop :=
  0 < h ∧ 0 < n ∧ Regular (decode h n f) f

def readNumbers (h n : Nat) (f : Nat → Nat → Nat) : Option (Table h) :=
  let P := decode h n f
  if 0 < h ∧ 0 < n ∧ checkCells h n f P.depth = true then some P else none

theorem readNumbers_eq : readNumbers h n f = some P ↔
    0 < h ∧ 0 < n ∧ P.n = n ∧ P.Ordinary ∧ P.Matches f := by
  unfold readNumbers
  dsimp only
  split
  · rename_i hx
    rw [Option.some.injEq]
    refine ⟨?_,?_⟩
    · rintro rfl
      exact ⟨hx.1,hx.2.1,rfl,decode_ordinary _ _ _,checkCells_iff.mp hx.2.2⟩
    rintro ⟨_,_,rfl,ho,hm⟩
    exact ho.decode_of_match hm
  rename_i hx
  simp only [reduceCtorEq, false_iff]
  rintro ⟨hh,hn,rfl,ho,hm⟩
  apply hx
  rw [ho.decode_of_match hm]
  exact ⟨hh,hn,checkCells_iff.mpr hm⟩

theorem readNumbers_accept : (readNumbers h n f).isSome = true ↔ ValidNumbers h n f := by
  unfold readNumbers
  dsimp only
  simp only [Option.isSome_ite,checkCells_iff,ValidNumbers,regular_iff_matches]
  rfl

theorem Matches.first_zero (hm : P.Matches f) (hn : 0 < P.n) (hr : 0 < r) (hh : r ≤ h) :
    f 1 r = 0 := by
  rw [hm 1 (by omega) hn r hr hh,depth_eq_zero]
  have := P.lt (by omega : 0 < 1) r
  omega

theorem Matches.no_holes (hm : P.Matches f) (ho : P.Ordinary)
    (hi : 0 < i) (hu : i ≤ P.n) {s : Nat} (hr : 0 < r) (hrs : r ≤ s) (hh : s ≤ h)
    (hz : f i r = 0) : f i s = 0 := by
  rw [hm _ hi hu _ hr (by omega),depth_eq_zero] at hz
  rw [hm _ hi hu _ (by omega) hh,depth_eq_zero]
  have := ho.marked.row_le hu hrs
  omega

theorem readNumbers_depth (ho : P.Ordinary) (hh : 0 < h) (hn : 0 < P.n) :
    readNumbers h P.n P.depth = some P :=
  readNumbers_eq.mpr ⟨hh,hn,rfl,ho,fun _ _ _ _ _ _ => rfl⟩

theorem readNumbers_unique {h n : Nat} {P Q : Table h} (a : P.Ordinary) (b : Q.Ordinary)
    (pn : P.n = n) (qn : Q.n = n) (p : P.Matches f) (q : Q.Matches f) : P = Q :=
  (a.depth_of_match p).unique (b.depth_of_match q) (pn.trans qn.symm)

end BM.Table
