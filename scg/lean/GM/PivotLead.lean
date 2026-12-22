import GM.PivotSelected
import GM.HeadStep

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

namespace Pivot
variable {rot : Pivot χ.Ω3}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}

open Critical
variable [T2Space S] [T2Space Shat] [Infinite α] {hd : χ.IsDisjoint}

def Perimeter (rot : Pivot χ.Ω3) (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ) :=
  ∀ n, 8 ≤ n → Even n → ∀ ω, (∀ t ∈ χ.Φ.longSides, IsBorderLabels x t (ω t)) →
    Four rot b0 cap hd F x n (5 ^ (2*x.Γ.E.ncard+2)*n) ω

theorem select (cl : IsPaintingClass χ A)
    (w : Perimeter rot (internal b) cap hd (T.accepted A) x)
    (e : b < Ω₃) (u : Costs T cap x b) :
    Selected rot (internal b) cap hd (T.accepted A) x := by
  intro n hn en ω k
  refine ⟨w n hn en ω k,?_⟩
  intro f t
  obtain ⟨a,l,g,⟨r⟩⟩ := u f t
  have h : Sum.inr (x.φ f) ∈ marks x := Or.inr ⟨f,t,rfl⟩
  refine Repair.rigid rot (Rim.repair hd cl (Rim.legal_mark h) r (d' := Ω₃)
    (fun a _ => ordinary a) (l.trans Ω₃_lt_Λ) (g.trans_lt e) (internal_mono g)
    (Or.inr ⟨rfl,x.internal_3_mem f t.1 t.2.1 t.2.2⟩) _ n (by omega))

structure Available (rot : Pivot χ.Ω3) (hd : χ.IsDisjoint) (m : Account T d) (cap : IsCappedSurface S Shat)
    (A : Set (ColouredPainting χ)) : Prop where
  low : ∀ {Q : SCG.Upper.Frame (j+1)} (f : Base P Q), Imports f (UpTo m cap) →
    ∀ {b}, b < Ω₃ → Visible (internal b) Q → Low rot (internal b) cap ((T.pull f).accepted A)
  rest : ∀ s x, x ∈ A → T.Allows s x →
    ∀ {Q : SCG.Upper.Frame (j+1)} (f : Base (future s) Q), Imports f (UpTo m cap) →
    ∀ {b}, b < Ω₃ → Visible (internal b) Q →
      Low rot (internal b) cap (((T.pull (forgetState s)).pull f).accepted A) ∧
      Perimeter rot (internal b) cap hd (((T.pull (forgetState s)).pull f).accepted A) x

theorem main_step (c : Critical T) (cl : IsPaintingClass χ A)
    (cs : ∀ x ∈ A, Companions x.Γ) (h : Available rot hd m cap A) :
    Ranked (T.accepted A) rot.flex (Due m cap highCharge) := by
  obtain ⟨n,r⟩ := rot.radius cap
  let small (x : ColouredPainting χ) := ¬Wide cap n x ∨ ¬(trios x).Nonempty
  refine first_rule (m.level_small cap) (Visible.high P) (m.level_named cap) below_three
    small ?_ ?_
  · apply handled_smaller le_rfl (start_three m cap)
    intro V g p
    have z := (h.low g p (Ω_pos _) (internal_visible (a := 0)
      (fun _ => Hull.zero) zero_le)) n
    have w := p.use (c.without_three m cap cl.similarly_oriented)
      (show apex ≤ UpTo m cap from le_self_add)
    refine ⟨0,Ω_pos _,Paid.split z ((w.paid z.vis).rename (f := id) (fun _ _ u => u)
      (fun _ _ _ _ _ e => rot.of_linear e)) (fun y => ¬Wide cap n y) ?_ ?_⟩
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
  have g₀ : ∀ y, ¬small y → rot.Firm y := fun y t =>
    r y (not_not.mp fun d => t (.inl d))
  refine ⟨b,l,trio_residual (cap := cap) hd cl t.1 (g₀ x big) y.supply ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun _ _ a => Palette.coloured _ a.1.1.2
  · exact fun _ _ a => ⟨a.1.1.1,g₀ _ a.1.2,a.2⟩
  · exact va.sub (fun _ _ a => a.1.1)
  · exact vs.sub (fun _ _ a => a.1.1)
  · exact not_not.mp fun u => big (Or.inr u)
  exact fun i z a => ⟨cs _ a.1.1.1,c.pairs t.2 (t := (g.atP i).val) a.1.1.2⟩

#print axioms main_step

end Pivot

end Paint

end
end SCG.GMT
