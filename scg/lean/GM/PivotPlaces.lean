import GM.Pivot
import GM.GoodPlaces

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

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

-- Adapted from GraphMinor/GM19/Defs3.lean (IsOutline).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
def Outline (M : Pivot χ.Ω3) (t : Set S → Spin) (X Y : Place χ)
    (τ : Arm X.P.Γ → Arm Y.P.Γ) : Prop :=
  (∀ A ∈ X.L.arms, τ A ∈ Y.L.arms) ∧
  InjOn τ X.L.arms ∧
  ∃ (σv : S → Set S) (σe : Set S → Set S),
    IsSubInflationIn (M.rep t X.P).Γ X.L.M Y.P.Γ σv σe ∧
    (∀ e ∈ X.L.M.edgeSet, σe e ∈ Y.L.M.edgeSet) ∧
    (∀ A ∈ X.L.arms, (τ A).π.length = A.π.length ∧
      ∀ (i : ℕ) (hi : i < A.π.length) (hi' : i < (τ A).π.length),
        (τ A).π[i] ∈ σv (A.π[i])) ∧
    (∀ A ∈ X.L.arms, ∀ v ∈ X.L.M.vertexSet, (σv v ∩ (τ A).V).ncard ≤ 1) ∧
    (∀ e ∈ X.L.M.edgeSet, χ.unionLE ((M.rep t X.P).φ e) (Y.P.φ (σe e)))

def outline (M : Pivot χ.Ω3) (Ω : QuasiOrder β) (x y : Labelled χ β) :=
  ∃ t τ, M.Outline t x.place y.place τ ∧ ∀ A ∈ x.place.L.arms, Ω.le (x.label A) (y.label (τ A))

def Priced (M : Pivot χ.Ω3) (b0 : Charge) (L : Family P (Place χ)) : Prop :=
  ∀ {k} {Q : SCG.Upper.Frame k} (f : Base P Q) {β : Type} (Ω : QuasiOrder β)
    (Z : Family Q β), ArmOrder b0 Ω Z → Paid b0 (labelled (L.pull f) Z) (outline M Ω)

theorem Priced.pull (h : Priced M b0 L) (f : Base P Q) : Priced M b0 (L.pull f) := by
  intro _ _ g _ Ω Z z
  exact h (f.thenBase g) Ω Z z

theorem Priced.sub (h : Priced M b0 L) (u : ∀ s x, L₁.on s x → L.on s x) :
    Priced M b0 L₁ := by
  intro _ _ f _ Ω Z z
  exact (h f Ω Z z).sub (fun _ _ d => ⟨u _ _ d.1,d.2⟩)

theorem Priced.plus (h : Priced M b0 L₁) (g : Priced M b0 L₂) :
    Priced M b0 (Paint.plus L₁ L₂) := by
  intro _ _ f _ Ω Z z
  exact fixed_union (h f Ω Z z) (g f Ω Z z)
    (fun _ _ a => Or.imp (fun e => ⟨e,a.2⟩) (fun e => ⟨e,a.2⟩) a.1)

structure Good (M : Pivot χ.Ω3) (b0 : Charge) (L : Family P (Place χ)) : Prop where
  static : IsWellBehavedPlaces (support L)
  cost : Priced M b0 L

theorem Good.sub (h : Good M b0 L) (e : ∀ s x, L₁.on s x → L.on s x) : Good M b0 L₁ :=
  ⟨IsWellBehavedPlaces.mono h.static (by rintro x ⟨s,a⟩; exact ⟨s,e _ _ a⟩),Priced.sub h.cost e⟩

theorem Good.pull (h : Good M b0 L) (f : Base P Q) : Good M b0 (L.pull f) :=
  ⟨IsWellBehavedPlaces.mono h.static (by rintro x ⟨s,a⟩; exact ⟨f.atP s,a⟩),Priced.pull h.cost f⟩

theorem Good.plus [T2Space S] (h : Good M b0 L₁) (g : Good M b0 L₂) : Good M b0 (Paint.plus L₁ L₂) := by
  refine ⟨IsWellBehavedPlaces.mono (IsWellBehavedPlaces.union h.static g.static) ?_,Priced.plus h.cost g.cost⟩
  rintro x ⟨s,d⟩
  exact Or.imp (fun a => ⟨s,a⟩) (fun a => ⟨s,a⟩) d

theorem Good.join [T2Space S] [Finite I] {A : I → Family P (Place χ)} (g : ∀ i, Good M b0 (A i)) :
    Good M b0 (Paint.join A) := by
  refine ⟨?_,?_⟩
  · apply IsWellBehavedPlaces.mono (IsWellBehavedPlaces.iUnion (C := fun i => support (A i))
      (fun i => (g i).static))
    rintro x ⟨s,i,h⟩
    exact mem_iUnion.mpr ⟨i,s,h⟩
  intro _ _ f β Ω Z z
  have u := Paid.sigma (C := fun _ : I => Labelled χ β)
    (U := fun i => labelled ((A i).pull f) Z) (T := fun _ => outline M Ω)
    z.cost.vis (fun i => (g i).cost f Ω Z z)
  refine u.represent (fun x p => p.2 = x) ?_ ?_
  · rintro s x ⟨⟨i,h⟩,m⟩
    exact ⟨⟨i,x⟩,⟨h,m⟩,rfl⟩
  rintro _ _ a b rfl rfl e
  cases e
  assumption

theorem Good.empty : Good M b0 (Layers.empty P (Place χ)) := by
  constructor
  · intro _ _ _ x h
    exact ((h 0).choose_spec).elim
  intro _ _ f β Ω Z z
  exact Paid.vacuous z.cost.vis _ (fun _ _ e => e.1)

def Repair (M : Pivot χ.Ω3) (b0 : Charge) (hd : χ.IsDisjoint) (F : Family P (ColouredPainting χ)) (θ : ℕ)
    (test : TangleDatum cap χ → Prop) :=
  ∃ L : Family P (Place χ), Good M b0 L ∧
    ∀ s (D : TangleDatum cap χ), F.on s D.P → test D →
      ∃ M : RootedLocation D.P.Γ, M.Isolates D.tb θ D.ord D.𝒯 ∧ L.on s ⟨hd,D.P,M⟩

theorem Repair.restrict {t t' : TangleDatum cap χ → Prop}
    {G : Family P (ColouredPainting χ)} (h : Repair M b0 hd F θ t)
    (e : ∀ s x, G.on s x → F.on s x) (u : ∀ D, t' D → t D) :
    Repair M b0 hd G θ t' := by
  obtain ⟨L,g,d⟩ := h
  exact ⟨L,g,fun s D a b => d s D (e _ _ a) (u _ b)⟩

theorem Repair.pull {t : TangleDatum cap χ → Prop}
    (h : Repair M b0 hd F θ t) (f : Base P Q) : Repair M b0 hd (F.pull f) θ t := by
  obtain ⟨L,g,d⟩ := h
  exact ⟨L.pull f,g.pull f,fun s D a => d (f.atP s) D a⟩

theorem rigid_outline (M : Pivot χ.Ω3) {x y : Labelled χ β}
    (a : Paint.outline Ω x y) : M.outline Ω x y := by
  obtain ⟨τ,h,l⟩ := a
  refine ⟨fun _ => 1,τ,?_,l⟩
  unfold Outline
  simp only [rep_one]
  exact h

theorem Good.rigid (M : Pivot χ.Ω3) (a : Paint.Good b0 L) : Good M b0 L := by
  refine ⟨a.static,?_⟩
  intro _ _ f β Ω Z z
  exact (a.cost f Ω Z z).rename (f := id) (fun _ _ g => g)
    (fun _ _ _ _ _ e => rigid_outline M e)

theorem Repair.rigid (M : Pivot χ.Ω3) {t : TangleDatum cap χ → Prop}
    (a : Paint.Repair b0 hd F θ t) : Repair M b0 hd F θ t := by
  obtain ⟨L,g,e⟩ := a
  exact ⟨L,Good.rigid M g,e⟩

#print axioms Repair.rigid
#print axioms Good.join

end Pivot

end Paint

end
end SCG.GMT
