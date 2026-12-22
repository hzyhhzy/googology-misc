import HardyGM.Origins

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs

/-- The local witness at a place can be bigger than the heart itself.
    Keep the source clock, size bound and label price in the class of
    admissible hearts. Only the larger unfiltered class is used for WQO. -/
structure Roster (P : Frame j) (A : Type) where
  all : Family P A
  part : ℕ → ℕ → ℕ → Family P A
  forget : ∀ {t z L : ℕ} {s x}, (part t z L).on s x → all.on s x
  more : ∀ {t z L z' L' : ℕ}, z ≤ z' → L ≤ L' →
    ∀ {s x}, (part t z L).on s x → (part t z' L').on s x

namespace Roster

def fixed (D : Family P A) : Roster P A :=
  ⟨D,fun _ _ _ => D,fun x => x,fun {_ _ _ _ _} _ _ {_ _} e => e⟩

def pull (C : Roster P A) (f : Base P Q) : Roster Q A :=
  ⟨C.all.pull f,fun t z L => (C.part t z L).pull f,fun x => C.forget x,
    fun {_ _ _ _ _} h u {_ _} e => C.more h u e⟩

def filter (C : Roster P A) (p : A → Prop) : Roster P A :=
  ⟨C.all.subset p,fun t z L => (C.part t z L).subset p,fun x => ⟨C.forget x.1,x.2⟩,
    fun {_ _ _ _ _} h u {_ _} e => ⟨C.more h u e.1,e.2⟩⟩

variable {α β Ω : Type} [Preorder Ω]

def plus (C₁ C₂ : Roster P (PartialPatchwork Ω α β)) :
    Roster P (PartialPatchwork Ω α β) :=
  ⟨GMT.union C₁.all C₂.all,fun t z L => GMT.union (C₁.part t z L) (C₂.part t z L),
    fun x => Or.imp C₁.forget C₂.forget x,fun {_ _ _ _ _} h u {_ _} e => Or.imp (C₁.more h u) (C₂.more h u) e⟩

def rooted (C : Roster P (PartialPatchwork Ω α β)) : Roster P (PartialPatchwork Ω α β) :=
  ⟨GMT.rooted C.all,fun t z L => GMT.rooted (C.part t z L),
    fun ⟨x,e,p⟩ => ⟨x,C.forget e,p⟩,fun {_ _ _ _ _} h u {_ _} ⟨x,e,p⟩ => ⟨x,C.more h u e,p⟩⟩

def allRoots (C : Roster P (PartialPatchwork Ω α β)) := C.plus C.rooted

def enlarge (C₁ C₂ : Roster P (PartialPatchwork Ω α β)) :
    Roster P (PartialPatchwork Ω α β) where
  all := GMT.enlarge C₁.all C₂.all
  part t z L := GMT.enlarge (C₁.part t z L) (C₂.part t z L)
  forget := by
    rintro t z L s x ⟨X,e,K,b,n,c⟩
    exact ⟨X,C₁.forget e,K,b,n,fun A u => C₂.forget (c A u)⟩
  more := by
    rintro t z L z' L' h v s x ⟨X,e,K,b,n,c⟩
    exact ⟨X,C₁.more h v e,K,b,n,fun A u => C₂.more h v (c A u)⟩

def broaden (C : Roster P (PartialPatchwork Ω α β)) (θ : ℕ) :=
  (C.filter (GMT.Short θ)).enlarge (fixed (narrow P (3*θ+1)))

end Roster
end Costs
#print axioms Costs.Roster.broaden
end
end SCG.Hardy
