import BMConvert
/-! Read absolute addresses. An edge may bypass a nearer choice. -/
namespace BM.Table
set_option autoImplicit false
variable {h n i j k r : Nat} {P Q : Table h} {f : Nat → Nat → Nat}

/-- Finite walk test for the parent-path requirement. -/
def markedB (P : Table h) : Bool := decide
  (∀ i < P.n+1, ∀ r < h, Chain P r (P.p i r) (P.p i (r+1)))

@[simp] theorem markedB_iff : P.markedB = true ↔ P.Marked := by
  rw [markedB,decide_eq_true_iff]
  constructor
  · intro test i hi r
    by_cases e : r < h
    · exact test i (by omega) r e
    rw [P.above (by omega : h < r+1)]
    exact .zero _ _ _
  intro m i hi r _
  exact m i (by omega) r

instance : Decidable P.Marked := decidable_of_iff _ markedB_iff

theorem emb_iff_finite {g : Nat → Nat} : Emb P Q g ↔
    g 0 = 0 ∧ g P.n ≤ Q.n ∧
    (∀ j < P.n+1, ∀ i < j, g i < g j) ∧
    (∀ i < P.n+1, ∀ r < h, Chain Q (r+1) (g i) (g (P.p i (r+1)))) := by
  constructor
  · intro e
    exact ⟨e.zero,e.bound,fun _ hj _ hi => e.mono hi (by omega),
      fun _ hi _ _ => e.edge (by omega) _ (by omega)⟩
  rintro ⟨z,b,m,e⟩
  refine ⟨z,b,fun _ hj => m _ (by omega) _ (by assumption),?_⟩
  intro i hi r hr
  obtain _|r := r
  · omega
  by_cases a : r < h
  · exact e i (by omega) r a
  rw [P.above (by omega : h < r+1),z]
  exact .zero _ _ _

instance {g : Nat → Nat} : Decidable (Emb P Q g) :=
  decidable_of_iff _ emb_iff_finite.symm

namespace Parents

structure Input (n : Nat) (f : Nat → Nat → Nat) (P : Table h) : Prop where
  rows : 0 < h
  cols : 0 < n
  len : P.n = n
  marked : P.Marked
  cells : ∀ i, 0 < i → i ≤ n → ∀ j, 0 < j → j ≤ h → f i j = P.p i j

def read (h n : Nat) (f : Nat → Nat → Nat) : Option (Table h) :=
  let P := build h n f
  if 0 < h ∧ 0 < n ∧ checkCells h n f P.p = true ∧ P.Marked then some P else none

theorem Input.built (d : Input n f P) : build h n f = P := by
  apply Table.ext d.len.symm
  intro i hi hu r hr hh
  have le : i ≤ n := hu
  have e := d.cells _ hi le _ hr hh
  rw [build_p le hr hh (by rw [e];exact P.lt hi _),e]

theorem read_iff : read h n f = some P ↔ Input n f P := by
  unfold read
  dsimp only
  split
  · rename_i e
    rw [Option.some.injEq]
    exact ⟨fun z => z ▸ Input.mk e.1 e.2.1 rfl e.2.2.2 (checkCells_iff.mp e.2.2.1),
      fun w => w.built⟩
  rename_i e
  constructor
  · intro z;contradiction
  intro d
  exfalso;apply e
  rw [d.built]
  exact ⟨d.rows,d.cols,checkCells_iff.mpr d.cells,d.marked⟩

theorem Input.unique (d : Input n f P) (e : Input n f Q) : P = Q :=
  Option.some.inj ((read_iff.mpr d).symm.trans (read_iff.mpr e))

theorem reread (o : P.Marked) (hh : 0 < h) (hn : 0 < P.n) :
    read h P.n P.p = some P :=
  read_iff.mpr ⟨hh,hn,rfl,o,fun _ _ _ _ _ _ => rfl⟩

end Parents
end BM.Table
