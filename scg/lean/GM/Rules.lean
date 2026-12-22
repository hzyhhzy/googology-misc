import GM.Marks
import GM.Phase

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

/-- The first painting has already been selected. Every state of this
problem extends one fixed state accepting its labels. -/
def Anchor (T : Palette P χ) (x : ColouredPainting χ) :=
  ∃ s, T.Allows s x ∧ ∀ t, P.ext s t

theorem anchor (w : T.Allows s x) : Anchor (T.pull (forgetState s)) x :=
  ⟨⟨s,P.refl s⟩,w,fun t => t.property⟩

def RuleLow : Prop :=
  ∀ {j k : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
    {S Shat α : Type} [TopologicalSpace S] [TopologicalSpace Shat]
    [T2Space S] [T2Space Shat] [Infinite α]
    {χ : ColourScheme S α} {cap : IsCappedSurface S Shat} {T : Palette P χ}
    {d : O} {m : Account T d} {f : Base P Q} {A : Set (ColouredPainting χ)},
    χ.IsDisjoint → IsPaintingClass χ A → Phase m cap f →
      ∀ {b : O}, b < cost cap d → Visible (internal b) Q →
        Low (internal b) cap ((T.pull f).accepted A)

def RuleAfter : Prop :=
  ∀ {j k : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
    {S Shat α : Type} [TopologicalSpace S] [TopologicalSpace Shat]
    [T2Space S] [T2Space Shat] [Infinite α]
    {χ : ColourScheme S α} {cap : IsCappedSurface S Shat} {T : Palette P χ}
    {d : O} {m : Account T d} {f : Base P Q} {A : Set (ColouredPainting χ)},
    ∀ hd : χ.IsDisjoint, IsPaintingClass χ A → Phase m cap f →
      ∀ {b : O}, b < cost cap d → Visible (internal b) Q →
        ∀ {x : ColouredPainting χ}, x ∈ A → Anchor T x → Drops T cap x b →
          After (internal b) cap hd ((T.pull f).accepted A) x

structure Rules : Prop where
  low : RuleLow
  after : RuleAfter

variable [T2Space S] [T2Space Shat]

omit [T2Space S] in
theorem After.sub {F G : Family P (ColouredPainting χ)} {hd : χ.IsDisjoint}
    (h : After b0 cap hd F x) (e : ∀ s y, G.on s y → F.on s y) : After b0 cap hd G x := by
  intro n v u ω w
  have k := h n v u ω w
  exact ⟨k.rep.restrict e (fun _ g => g),fun a => (k.dist a).restrict e (fun _ g => g),
    fun a => (k.free a).restrict e (fun _ g => g),
    fun t i => (k.side t i).restrict e (fun _ g => g),
    fun t i l => (k.inside t i l).restrict e (fun _ g => g)⟩

variable [Infinite α]

theorem Rules.step (h : Rules) (u : d < Λ) (z : BeforeCost (cost cap d))
    (w : BeforeLevel (cost cap d) j (m.level cap)) (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) :
    Ranked (T.accepted A) linear (Due m cap (internal (cost cap d))) := by
  obtain ⟨n,r⟩ := rigid_radius cap χ
  have e : cost cap d < Λ := reserve_lt u _
  have pos : 0 < cost cap d := reserve_pos _ _
  refine first_rule (m.level_small cap) (visibleCost m.main cap u) (m.level_named cap)
    (large_internal pos e.le) (fun y => ¬Wide cap n y) ?_ ?_
  · apply handled_below e.le le_self_add
    intro V g p
    exact ⟨0,pos,h.low hd cl (m := m) (cap := cap) (f := g) ⟨u,z,w,p⟩ pos
      (internal_vis (fun _ => Hull.zero) (Ω_pos _)) n⟩
  intro s x t big
  obtain ⟨b,l,c,o⟩ := m.drop cap u t.2
  apply handled_below e.le le_self_add
  intro V g p
  have ph : Phase (m.pull (forgetState s)) cap g := ⟨u,z,w,p⟩
  have v := c.pull g
  have va := h.low hd cl ph l v
  have vb := h.after hd cl ph l v t.1 (anchor t.2) o
  have y := ((m.pull (forgetState s)).funded c).pull g
  refine ⟨b,l,residual (cap := cap) hd cl t.1 (r _ (not_not.mp big)) y.supply ?_ ?_ ?_ ?_⟩
  · exact fun _ _ a => Palette.coloured _ a.1.1.2
  · exact fun _ _ a => ⟨a.1.1.1,r _ (not_not.mp a.1.2),a.2⟩
  · exact va.sub (fun _ _ a => a.1.1)
  exact vb.sub (fun _ _ a => a.1.1)

#print axioms Rules.step

end Paint

end
end SCG.GMT
