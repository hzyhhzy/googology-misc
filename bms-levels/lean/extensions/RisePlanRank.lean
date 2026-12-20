import RiseOrder
/-! The compressed parent-address formula with a canonical source. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


structure Plan where
  spine : Spine
  initial : Nat
deriving Repr

namespace Plan

def Valid (h : Nat) (C : Plan) :=
  C.spine.Legal h ∧ C.spine.mass+C.initial ≤ C.spine.depth

def width (C : Plan) := C.spine.width C.initial C.initial

def source (C : Plan) (h : Nat) : Table h :=
  fresh (diag h 1) 1 C.spine (.run 1 C.initial)

def parent (C : Plan) (i r : Nat) :=
  if i = 1 then 0 else C.spine.col C.initial C.initial 1 (.run 1 C.initial) (i-1) r

def output (C : Plan) (h : Nat) := build h C.width C.parent

@[simp] theorem output_n (C : Plan) (h : Nat) : (C.output h).n = C.width := rfl
@[simp] theorem source_n (C : Plan) (h : Nat) : (C.source h).n = 1+C.spine.span := rfl

variable {C : Plan}

theorem Valid.seed (w : C.Valid h) :
    Seed (diag h 1) 1 C.spine.depth C.spine (.run 1 C.initial) := by
  refine ⟨Nat.one_pos,Nat.le_refl _,w.1,w.2,Nat.le_refl _,?_,.run _ Nat.one_pos _ _⟩
  have z : (diag h 1).control 1 = 0 := by
    apply (diag h 1).control_unique (.inl rfl)
    intro r _
    have := (diag h 1).lt Nat.one_pos r;omega
  rw [z]
  exact w.1.depth_pos

theorem Valid.ordinary (w : C.Valid h) : (C.source h).Ordinary :=
  w.seed.fresh_ordinary (diag_ordinary _ _)

theorem Valid.work (w : C.Valid h) :
    Work (C.source h) 1 C.spine.depth C.initial C.initial C.spine (.run 1 C.initial) :=
  ⟨w.seed.raw,w.ordinary,.init _ _,by
    refine ⟨by omega,Nat.le_refl _,?_⟩
    intro i r hi hi' _ _
    rw [source_n] at hi';omega⟩

theorem realizes (out : Out P 1 C.initial C.initial C.spine (.run 1 C.initial))
    (_size : P.n = C.width) (hi : 0 < i) (hi' : i ≤ C.width) (hr : 0 < r) :
    P.p i r = C.parent i r := by
  unfold parent
  by_cases f : i = 1
  · rw [if_pos f,f];have := P.lt Nat.one_pos r;omega
  rw [if_neg f]
  unfold width at hi'
  have q := out.cells (by omega : 0 < i-1) (by omega) hr
  rw [Nat.add_sub_of_le hi] at q
  exact q

theorem ext (out : Out P 1 C.initial C.initial C.spine (.run 1 C.initial))
    (size : P.n = C.width) : C.output h = P := by
  apply Table.ext size.symm
  intro i hi hi' r hr hr'
  have f := realizes out size hi hi' hr
  rw [output_n] at hi'
  unfold output
  rw [build_p (f := C.parent) hi' hr hr' (by rw [← f];exact P.lt hi _),f]

theorem Valid.result [R : Rank h] (w : C.Valid h) :
    Normal (C.source h) (C.output h) ∧
      Out (C.output h) 1 C.initial C.initial C.spine (.run 1 C.initial) := by
  obtain ⟨P,slot,e,o,out⟩ := w.work.form
  have size : P.n = C.width := by
    have eq := slot.size
    rw [source_n] at eq;unfold width;omega
  have g := out.good size w.1 w.2 o
  rw [ext out size]
  exact ⟨⟨g.standard,e⟩,out⟩

theorem Valid.normal [R : Rank h] (w : C.Valid h) :
    Normal (C.source h) (C.output h) := w.result.1

include h in
theorem Valid.parents [R : Rank h] (w : C.Valid h)
    (hi : 0 < i) (hi' : i ≤ C.width) (hr : 0 < r) :
    (C.output h).p i r = C.parent i r :=
  realizes w.result.2 rfl hi hi' hr

end Plan
end BM.Table.Rise
