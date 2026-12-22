import SCGLoomPin

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
variable {U R : Type} {B : Loom U R} {j' : U} {r' : R} {f : A.Pt → B.Pt}
open Scale

theorem enough (s : ℕ) : 2 * allowance s < Fintype.card (Site (size s)) := by
  have a := (cost_lt s).trans (defects_lt s)
  have z := low (size s)
  have u : size s ≤ size s * size s := Nat.le_mul_of_pos_right _ (by omega)
  rw [Stamp.base_card]
  omega

theorem double {a b : ℕ} (l : 2 * a ≤ b) : 4 * allowance a ≤ allowance b := by
  have h := Nat.mul_le_mul_right 4 (Nat.mul_le_mul l l)
  rw [show 2*a*(2*a)*4 = 4*allowance a by unfold allowance; ring1] at h
  exact h

def Trim (A : Loom I L) :=
  ∀ l, A.port l < 4 ∧ 2*A.weight l ≤ A.budget (A.src l)

variable [Fintype I] [Fintype U]

def Lands (A : Loom I L) (B : Loom U R) (f : A.Pt → B.Pt) (i : I) (j : U) :=
  Faces B.graph B.toAxis Sigma.fst j (A.budget i) (allowance (A.budget i)) (f ∘ A.old i)

theorem lands [Nonempty U] (g : Routing A.graph B.graph f) (i : I) :
    ∃ j, A.Lands B f i j :=
  ((A.tight i).top g).sink (enough _) _ _

omit [Fintype I] in
theorem Lands.small (h : A.Lands B f i j') (p : j' ∉ B.side r')
    (q : B.weight r' ≤ A.budget i) :
    mass ((f ∘ A.old i) ⁻¹' B.seam.branch r') ≤ allowance (A.budget i) :=
  h r' p (show B.graph.width (B.seam.branch r') ≤ _ by rw [B.seam.width,B.seam_w]; exact q)

theorem Lands.shrink (h : A.Lands B f i j') (g : Routing A.graph B.graph f)
    (p : j' ∉ B.side r') (q : B.weight r' ≤ A.budget i) :
    mass ((f ∘ A.old i) ⁻¹' B.seam.branch r') ≤ allowance (B.weight r') := by
  let s := B.seam.branch r'
  have t : B.graph.width s ≤ B.weight r' := (B.seam.width _).le.trans (B.seam_w _).le
  have m := (A.board.tight i (q.trans_lt (cut_lt _))).top g s t
  apply m.resolve_right
  intro v
  have a := h.small p q
  have e := mass.compl ((f ∘ A.old i) ⁻¹' s)
  have z : allowance (B.weight r') ≤ allowance (A.budget i) :=
    Nat.mul_le_mul_right 4 (Nat.mul_le_mul q q)
  have l := enough (A.budget i)
  change mass ((f ∘ A.old i) ⁻¹' s) ≤ _ at a
  change mass ((f ∘ A.old i) ⁻¹' s)ᶜ ≤ allowance (B.weight r') at v
  unfold extent at *
  omega

theorem Lands.pin [Fintype R] (h : A.Lands B f i j') (g : Routing A.graph B.graph f)
    (w : A.Rules B f) (t : B.Trim) (e : A.budget i = B.budget j') :
    A.Pinned B f i j' := by
  let Y := {r // B.src r = j'}
  let v : Y → Fin 4 := fun r => ⟨_,(t r.val).1⟩
  have inj : Function.Injective v := fun x y z => Subtype.ext
    (B.unique (x.property.trans y.property.symm) (congrArg Fin.val z))
  have l : Fintype.card Y ≤ 4 := (Fintype.card_le_of_injective v inj).trans_eq (Fintype.card_fin _)
  apply w.pin g e
  let u := fun r : Y => (f ∘ A.old i) ⁻¹' B.seam.branch r.val
  refine (mass.cover u (r := allowance (A.budget i) / 4) ?_ ?_).trans ?_
  · intro x
    have k : 2*B.weight x.val ≤ A.budget i := (t x.val).2.trans_eq
      ((congrArg B.budget x.property).trans e.symm)
    have p : j' ∉ B.side x.val := fun w => B.self _ ((congrArg (fun y => y ∈ B.side x.val) x.property).mpr w)
    have b := h.shrink g p (by omega)
    have c := double k
    change mass ((f ∘ A.old i) ⁻¹' B.seam.branch x.val) ≤ _
    omega
  · intro x d
    have ne : j' ≠ ((f ∘ A.old i) x).1 := by
      intro u
      apply d
      subst j'
      exact ⟨_,rfl⟩
    obtain ⟨r,p,q⟩ := B.first ne
    exact ⟨⟨r,p⟩,q⟩
  exact (Nat.mul_le_mul_right _ l).trans (by omega)

#print axioms Lands.pin

end Loom

end
end SCG.Graph
