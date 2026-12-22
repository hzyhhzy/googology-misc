import HardyFragments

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

open Graph Upper.CutNode
variable {p i : ℕ} {b : Allowance} {L : Envelope} {C : Profile}
  {W Y : Family P (CutNode p)}

variable {F : Amplifier} {P' G : ℕ → ℕ}

def UniformCores :=
  ∃ P G, ∃ F : Amplifier, Poly P ∧ Elementary G ∧ Elementary F.val ∧ ∀ p, 5 ≤ p → CorePrice p (P p) (G p) F

def stages (F : Amplifier) := ((cutProfile F).iter 3).steps+7

theorem CorePrice.connected (h : CorePrice p n c F) :
    Tiered (allOf single (Connected p)) connectedRel (fun _ => 0)
      (Allowance.cap 3 reserveTags n (stages F))
      (Allowance.initial 3 reserveTags n c (stages F))
      (fun x => connCharge ((cutProfile F).iter 3).gain (p+x.n)) :=
  CorePrice.conn (b := Allowance.start 3 reserveTags n c) h le_rfl le_rfl

theorem UniformCores.connected (h : UniformCores) : UniformConnected := by
  obtain ⟨P,G,F,l,c,hf,u⟩ := h
  refine uniform_of_bounds (Allowance.poly 3 reserveTags (stages F) l)
    (Allowance.elem 3 reserveTags (stages F) l c) (cut_elem F hf) ?_
  intro p
  apply CorePrice.connected
  by_cases t : 5 ≤ p
  · exact u p t
  exact CorePrice.small (by omega)

theorem UniformCores.growth (h : UniformCores) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      PolyEq scg hardy ∧ PolyEq sscg hardy := h.connected.free.growth

theorem small_connected_prices :
    ∃ n c r, ∀ p, p ≤ 4 → Tiered (allOf single (Connected p)) connectedRel (fun _ => 0)
      n c (fun x => tower r (p+x.n)) := by
  let f := Amplifier.const 1
  obtain ⟨r,v⟩ := cut_elem f (Elementary.const 1)
  refine ⟨Allowance.cap 3 reserveTags 0 (stages f),
    Allowance.initial 3 reserveTags 0 0 (stages f),r,fun p w => ?_⟩
  have h := CorePrice.connected (F := f) (n := 0) (c := 0) (CorePrice.small w)
  exact Tiered.mono h le_rfl le_rfl fun _ => v _

theorem small_free_prices :
    ∃ n c r, ∀ p, p ≤ 4 → Tiered (allOf single (Free p)) (excluded p) (fun _ => 0)
      n c (fun x => tower r (p+cost x.val)) := by
  obtain ⟨n,c,r,t⟩ := small_connected_prices
  obtain ⟨j,o⟩ := bag_elem r
  exact ⟨n+14,c+3*n+55,j,fun p w =>
    Tiered.mono (connected_free (t p w)) le_rfl le_rfl (fun _ => o _)⟩

#print axioms UniformCores.growth
#print axioms small_free_prices

end
end SCG.Hardy
