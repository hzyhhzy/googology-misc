import GM.Leading

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}



namespace Critical
variable [T2Space S] [T2Space Shat] [Infinite α] {hd : χ.IsDisjoint}

theorem step (c : Critical T) (cl : IsPaintingClass χ A)
    (cs : ∀ x ∈ A, Companions x.Γ) (h : Available hd m cap A) :
    Ranked (T.accepted A) linear (Due m cap highCharge) := by
  obtain ⟨n,r⟩ := rigid_radius cap χ
  let small (x : ColouredPainting χ) := ¬Wide cap n x ∨ ¬(trios x).Nonempty
  refine first_rule (m.level_small cap) (Visible.high P) (m.level_named cap) below_three
    small ?_ ?_
  · apply handled_smaller le_rfl (start_three m cap)
    intro V g p
    have z := (h.low g p (Ω_pos _) (internal_visible (a := 0)
      (fun _ => Hull.zero) zero_le)) n
    have w := p.use (c.without_three m cap cl.similarly_oriented)
      (show apex ≤ UpTo m cap from le_self_add)
    refine ⟨0,Ω_pos _,Paid.split z (w.paid z.vis) (fun y => ¬Wide cap n y) ?_ ?_⟩
    · exact fun _ _ d i => ⟨d.1,i⟩
    exact fun _ _ d i => ⟨d.1,d.2.resolve_left i⟩
  intro s x t big
  obtain ⟨b,l,k,o⟩ := c.drop cap t.2
  apply handled_smaller le_rfl (start_three m cap)
  intro V g p
  have v := k.pull g
  obtain ⟨va,vb⟩ := h.rest s x t.1 t.2 g p l v
  have vs := select cl vb l (o.pull g)
  have y := ((m.pull (forgetState s)).funded k).pull g
  have g₀ : ∀ y, ¬small y → Rigid y := fun y t =>
    r y (not_not.mp fun d => t (.inl d))
  refine ⟨b,l,trio_residual (cap := cap) hd cl t.1 (g₀ x big) y.supply ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun _ _ a => Palette.coloured _ a.1.1.2
  · exact fun _ _ a => ⟨a.1.1.1,g₀ _ a.1.2,a.2⟩
  · exact va.sub (fun _ _ a => a.1.1)
  · exact vs.sub (fun _ _ a => a.1.1)
  · exact not_not.mp fun u => big (Or.inr u)
  exact fun i z a => ⟨cs _ a.1.1.1,c.pairs t.2 (t := (g.atP i).val) a.1.1.2⟩

#print axioms step
end Critical

end Paint

end
end SCG.GMT
