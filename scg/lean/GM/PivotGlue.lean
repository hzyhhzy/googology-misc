import GM.PivotFragment
import GM.GlueSlices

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
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}
variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}

variable [Nonempty α] {Y : I → Type} [∀ t, TopologicalSpace (Y t)]
  [∀ t, T2Space (Y t)] [∀ t, Nonempty (Y t)] {ψ : ∀ t, Y t → S}

open Slice
-- Adapted from GraphMinor/GM19/Section5l.lean (glueE_eq).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

omit [Nonempty α] [∀ i, Nonempty (Y i)] in
theorem assemble (cover : IsCover K ψ) (D : ∀ i, FrameData χ.Φ x.Γ K (ψ i))
    (r : ∀ i, Set (Y i) → Spin) :
    ∃ t : Set S → Spin, ∀ i, Linked x (ψ i) t (r i) := by
  let hit (e : Set S) (i : I) := ((ψ i) ⁻¹' e).Nonempty
  let t := fun e : Set S =>
    if h : ∃ i, hit e i then r h.choose ((ψ h.choose) ⁻¹' e) else 1
  refine ⟨t,fun i e he a b => ?_⟩
  have q : ∃ j, hit e j := ⟨i,b⟩
  have u : q.choose = i := by
    obtain ⟨w,d⟩ := q.choose_spec
    have z := (D i).pull.subset_R he a b
    obtain ⟨y,g⟩ := (z.trans (image_subset_range _ _)) d
    have off : ψ q.choose w ∉ K.U :=
      fun k => x.Γ.disjoint_V he d ((D i).pull.inter ⟨(he.2.1 d).1,k⟩).1
    exact congrArg Sigma.fst (cover.one _ _ w y g.symm off)
  unfold t
  rw [dite_eq_left q,u]

theorem glue [Finite I] (v : Visible b0 P) (F : IsFeature χ.Φ K)
    (cover : IsCover K ψ)
    (D : ∀ t, ∀ x : within K A, FrameData χ.Φ x.val.Γ K (ψ t))
    (a : ∀ x : within K A, IsAnchored x.val.Γ K)
    (h : ∀ (t : I) (p : within K A) (flip : Set (Y t) → Bool) (a₀ : α),
      ∃ B : Set (ColouredPainting (fragScheme χ a₀ (D t p) F flip)),
        (∀ x : within K A, fragPainting (D t p) F flip x.val (D t x) (a x) ∈ B) ∧
        Paid b0 ((palette T a₀ (D t p) F flip).accepted B) (Pivot.flex (χ := fragScheme χ a₀ (D t p) F flip) M)) :
    Paid b0 ((T.accepted A).subset (hits K)) M.flex := by
  by_cases r : Nonempty (within K A)
  case neg =>
    exact Paid.vacuous v _ (fun _ x u => r ⟨x,u.1.1,u.2⟩)
  obtain ⟨p⟩ := r
  let a₀ : α := Classical.arbitrary α
  have w := fun t => (D t p).exists_flip
  choose flip z using w
  choose B memB pay using fun t => h t p (flip t) a₀
  let L t := palette T a₀ (D t p) F (flip t)
  let C t := ColouredPainting (fragScheme χ a₀ (D t p) F (flip t))
  let U : ∀ t, Family P (C t) := fun t => (L t).accepted (B t)
  have b := Paid.pi (U := U) (T := fun i => Pivot.flex (χ := fragScheme χ a₀ (D i p) F (flip i)) M) v pay
  let B₀ := {R : Set S | R ⊆ K.V}
  have : Finite B₀ := K.finite_V.finite_subsets.to_subtype
  have c := Paid.finite v (allOf P B₀) Eq (fun _ => rfl)
  let leg (x : within K A) (t : I) : C t :=
    fragPainting (D t p) F (flip t) x.val (D t x) (a x)
  refine Paid.fromCut (fun x => x ∈ A ∧ hits K x) ?_ (fun _ _ e => ⟨e.1.1,e.2⟩)
  refine (c.product b).rename (f := fun x => (handle K x.val,leg x)) ?_ ?_
  · intro s x d
    exact ⟨trivial,fun t => ⟨memB t x,allowed d.1.2 (D t x) (a x)⟩⟩
  intro s x y _ _ e
  have u : K.V ∩ x.val.Γ.V = K.V ∩ y.val.Γ.V := congrArg Subtype.val e.1
  have same : ∀ z ∈ K.V, z ∈ x.val.Γ.V ↔ z ∈ y.val.Γ.V := by
    intro z i
    exact ⟨fun t => (u ▸ (⟨i,t⟩ : z ∈ K.V ∩ x.val.Γ.V) : z ∈ K.V ∩ y.val.Γ.V).2,
      fun t => (u.symm ▸ (⟨i,t⟩ : z ∈ K.V ∩ y.val.Γ.V) : z ∈ K.V ∩ x.val.Γ.V).2⟩
  have l : ∀ i, ∃ r, linear (Pivot.rep (χ := fragScheme χ a₀ (D i p) F (flip i)) M r
      (leg x i)) (leg y i) := e.2
  choose r h using l
  obtain ⟨t,z'⟩ := assemble cover (fun i => D i x) r
  have w := fun i => M.fragment (D i x) (z' i) (a x) (h i)
  unfold linear at w
  choose sv se le using w
  exact ⟨t,_,_,glue_coloured (ψ := ψ) (Γ₀ := fun _ => p.val.Γ) (D₀ := fun t => D t p)
    (hF := F) (flip := flip) (P₁ := M.rep t x.val) (P₂ := y.val)
    (D₁ := fun i => M.frame t (D i x)) (D₂ := fun i => D i y)
    (hA₁ := a x) (hA₂ := a y) (a₀ := a₀) le z same cover⟩

#print axioms glue
end Pivot

end Paint

end
end SCG.GMT
