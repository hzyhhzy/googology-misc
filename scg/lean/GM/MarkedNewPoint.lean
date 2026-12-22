import GM.MarkedDivide

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

abbrev Tag (Ω : Type) (n : ℕ) := GM20.Discrete (EdgeCode n) × Ω

def tickets (Y : Family P Ω) (n : ℕ) : Family P (Tag Ω n) :=
  (allOf P (GM20.Discrete (EdgeCode n))).pair Y

theorem ticket_price (y : Paid highCharge Y (· ≤ ·)) (n : ℕ) :
    Paid highCharge (tickets Y n) (· ≤ ·) := by
  have : Finite (GM20.Discrete (EdgeCode n)) := (inferInstance : Finite (EdgeCode n))
  exact (Paid.finite y.vis _ Eq (fun _ => rfl)).product y

structure NewPoint (Q : Patchwork Ω α β) (n : ℕ) (S : Patchwork (StepLabel Ω n) α β)
    (v : α) (D : Set β) : Prop where
  step : VertexStep Q S v D n
  tag : ∀ e, S.φ e = stepLabel Q S v D n e

variable {S S' : Patchwork (StepLabel Ω N) α β} {v : α} {f : β}

omit [Preorder Ω] [Preorder Φ] in
theorem step_inl (R : Patchwork Ω α β) (S : Patchwork Φ α β)
    (v : α) (N : ℕ) (i : e ∉ J) :
    stepLabel R S v J N e = Sum.inl (R.φ e) := by
  unfold stepLabel
  erw [ite_eq_right i]

omit [Preorder Ω] in
theorem NewPoint.turn (A : Motion Ω) (d : NewPoint R N S v J)
    (r : ∀ e ∈ J, t e = 1) :
    NewPoint (A.roll t R) N ((A.plus (Tag Ω N)).roll t S) v J := by
  obtain ⟨h,k⟩ := d
  refine ⟨⟨h.v_notMem,h.vertexSet_eq,h.edgeSet_eq,h.dom_eq,h.A_subset,
    h.ends_ne,?_,h.Δ_ne,?_,?_⟩,?_⟩
  · intro e m i
    rw [Motion.μ,Motion.μ,k,step_inl _ _ _ _ i,h.μ_ne e m i]
    rfl
  · intro e i
    rw [Motion.μ,Motion.μ,r e i,Motion.word_one,Motion.word_one]
    exact h.μ_subset _ i
  · intro e i
    rw [Motion.μ,r e i,Motion.word_one]
    exact h.length_le _ i
  intro e
  rw [Motion.φ,k]
  by_cases i : e ∈ J
  · rw [r _ i,(A.plus (Tag Ω N)).one]
    simp only [stepLabel,edgeCode,Motion.μ,Motion.φ,r _ i,Motion.word_one,A.one]
    rfl
  rw [step_inl _ _ _ _ i, step_inl _ _ _ _ i]
  rfl

omit [Preorder Ω] in
theorem NewPoint.valid (A : Motion Ω) (d : NewPoint R N S v J)
    (y : Valid A Y U s R L) (n : Disjoint L J) :
    Valid (A.plus (Tag Ω N)) (join Y (tickets Y N)) (line U (Tag Ω N)) s S L := by
  refine ⟨fun e m => ?_,?_⟩
  · rw [d.tag]
    exact code_used _ _ y.1 (d.step.edgeSet_eq ▸ m)
  intro e m
  obtain ⟨p,u⟩ := y.2 _ m
  rw [d.tag, step_inl _ _ _ _ (Set.disjoint_left.mp n m)]
  exact ⟨p,_,u,trivial,rfl⟩

#print axioms NewPoint.turn

end Marked

end Halls

end
end SCG.GMT
