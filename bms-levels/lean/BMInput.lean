import BMNormalize
/-! Reading levels or absolute addresses. Even in parent mode the table
must be reconstructible by nearest-smaller search on its depths. -/
namespace BM.Table
set_option autoImplicit false
variable {h n m i j k W : Nat} {P Q X Y O U V : Table h} {sparse fixed : Bool}
variable {f : Nat → Nat → Nat}


inductive Format
  | numbers
  | parents
deriving DecidableEq, Repr

def view (P : Table h) (fmt : Format) : Nat → Nat → Nat :=
  match fmt with
  | .numbers => P.depth
  | .parents => P.p

structure Input (fmt : Format) (n : Nat) (f : Nat → Nat → Nat) (P : Table h) : Prop where
  rows : 0 < h
  cols : 0 < n
  len : P.n = n
  ordinary : P.Ordinary
  cells : ∀ i, 0 < i → i ≤ n → ∀ j, 0 < j → j ≤ h → f i j = P.view fmt i j

def readParents (h n : Nat) (f : Nat → Nat → Nat) : Option (Table h) :=
  let P := build h n f
  if 0 < h ∧ 0 < n ∧ checkCells h n f P.p = true ∧ P.Ordinary then some P else none

def readInput (fmt : Format) (h n : Nat) (f : Nat → Nat → Nat) : Option (Table h) :=
  match fmt with
  | .numbers => readNumbers h n f
  | .parents => readParents h n f

theorem Input.built (d : Input .parents n f P) : build h n f = P := by
  apply Table.ext d.len.symm
  intro i hi hu r hr hh
  have le : i ≤ n := hu
  have e : f i r = P.p i r := d.cells _ hi le _ hr hh
  rw [build_p le hr hh (by rw [e];exact P.lt hi _),e]

theorem parents_read : readParents h n f = some P ↔ Input .parents n f P := by
  unfold readParents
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
  exact ⟨d.rows,d.cols,checkCells_iff.mpr d.cells,d.ordinary⟩

variable {fmt out : Format}

theorem input_read : readInput fmt h n f = some P ↔ Input fmt n f P := by
  cases fmt with
  | parents => exact parents_read
  | numbers =>
    rw [readInput,readNumbers_eq]
    constructor
    · rintro ⟨a,b,c,o,m⟩
      exact ⟨a,b,c,o,by rw [←c];exact m⟩
    intro w
    exact ⟨w.rows,w.cols,w.len,w.ordinary,by
      have z := w.cells
      rw [←w.len] at z;exact z⟩

theorem Input.unique (d : Input fmt n f P) (e : Input fmt n f Q) : P = Q :=
  Option.some.inj ((input_read.mpr d).symm.trans (input_read.mpr e))

theorem Ordinary.reread (o : P.Ordinary) (hh : 0 < h) (hn : 0 < P.n) (fmt : Format) :
    readInput fmt h P.n (P.view fmt) = some P :=
  input_read.mpr ⟨hh,hn,rfl,o,fun _ _ _ _ _ _ => rfl⟩

theorem Normal.nonempty [R : Rank h] (v : Normal P Q) (hp : 0 < P.n) : 0 < Q.n :=
  ((expand_below hp 0).thenWeak v.eq.1).term.1

end BM.Table
