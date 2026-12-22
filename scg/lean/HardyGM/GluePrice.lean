import HardyGM.CutPrice
import HardyGM.Reindex
import GM.PivotGlue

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice
variable {Y : I → Type} [∀ t, TopologicalSpace (Y t)]
  [∀ t, T2Space (Y t)] [∀ t, Nonempty (Y t)] {ψ : ∀ t, Y t → S}
  [T2Space S] {K : GM19.Drawing S} {m : ℕ}
  {A : Set (ColouredPainting χ)} {C : Roster P (ColouredPainting χ)}

def glueFee (F : Fare) (vertices copies : ℕ) :=
  groupFee (sliceFee F vertices copies) (2^vertices) copies

theorem glue_uniform {F : ℕ → Fare} {K L : ℕ → ℕ}
    (a : Costs.Uniform F) (b : Tame K) (d : Tame L) :
    Costs.Uniform (fun p => glueFee (F p) (K p) (L p)) :=
  (slice_uniform a b d).group b.exp d

-- Adapted from GraphMinor/GM19/Section5l.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
theorem glue [Finite I] (hf : IsFeature χ.Φ K) (a₀ : α)
    (cover : IsCover K ψ) (p : within K A)
    (d : ∀ i, ∀ x : within K A, FrameData χ.Φ x.val.Γ K (ψ i))
    (a : ∀ x : within K A, IsAnchored x.val.Γ K)
    (cards : Nat.card I ≤ m) (sheets : ∀ i, SheetBound (ψ i) m)
    (h : ∀ (i : I) (flip : Set (Y i) → Bool),
      IsPaperFlip χ.Φ K (ψ i) (d i p).pull.frag.isSurface flip →
      ∃ B : Roster P (ColouredPainting (fragScheme χ a₀ (d i p) hf flip)),
        (∀ x : within K A, ∀ t z L s, ((kept C).part t z L).on s x.val →
          (B.part t (sliceSize K.V.ncard m z) L).on s
            (fragPainting (d i p) hf flip x.val (d i x) (a x))) ∧
        Check (kept B) (Pivot.flex (χ := fragScheme χ a₀ (d i p) hf flip) rot) M u₀ F) :
    Check ((kept C).lift (fun x : within K A => x.val))
      (fun x y => rot.flex x.val y.val) M u₀ (glueFee F K.V.ncard m) := by
  choose flip ok using fun i => (d i p).exists_flip
  choose B memB pay using fun i => h i (flip i) (ok i)
  let leg (x : within K A) (i : I) :=
    fragPainting (a₀ := a₀) (d i p) hf (flip i) x.val (d i x) (a x)
  let R := fun i (x y : within K A) =>
    Pivot.flex (χ := fragScheme χ a₀ (d i p) hf (flip i)) rot (leg x i) (leg y i)
  let L := (kept C).lift (fun x : within K A => x.val)
  have u (i : I) : Check L (R i) M u₀ (sliceFee F K.V.ncard m) := by
    refine Check.map (C := L) (V := kept (B i)) (R := R i)
      (S := Pivot.flex (χ := fragScheme χ a₀ (d i p) hf (flip i)) rot)
      (pay i) _ _ (slice_large _ _) (fun x y => y = leg x i) ?_ ?_
    · intro t z k s x v
      have r : ((kept C).part t z k).on s x.val := v
      refine ⟨leg x i,⟨?_,sliced (d₀ := d i p) (hf := hf) (flip := flip i) (a₀ := a₀)
        r.2 (sheets i) _ (a x)⟩,rfl⟩
      change ((B i).part t _ (1*k)).on s _
      rw [one_mul]
      exact memB i x _ _ _ _ r
    rintro x y _ _ rfl rfl v
    exact v
  have : Finite {R : Set S | R ⊆ K.V} := K.finite_V.finite_subsets.to_subtype
  refine fun {k Q} f => Check.group (C := L) (R := fun x y => rot.flex x.val y.val)
    (fun x => handle K x.val) (handle_count K).le cards R u ?_ f
  intro x y e w
  have g : K.V ∩ x.val.Γ.V = K.V ∩ y.val.Γ.V := congrArg Subtype.val e
  have same : ∀ z ∈ K.V, z ∈ x.val.Γ.V ↔ z ∈ y.val.Γ.V := by
    intro z i
    exact ⟨fun t => (g ▸ (⟨i,t⟩ : z ∈ K.V ∩ x.val.Γ.V) : z ∈ K.V ∩ y.val.Γ.V).2,
      fun t => (g.symm ▸ (⟨i,t⟩ : z ∈ K.V ∩ y.val.Γ.V) : z ∈ K.V ∩ x.val.Γ.V).2⟩
  have l : ∀ i, ∃ r, linear (Pivot.rep (χ := fragScheme χ a₀ (d i p) hf (flip i)) rot r
      (leg x i)) (leg y i) := w
  choose r g using l
  obtain ⟨t,z'⟩ := Pivot.assemble cover (fun i => d i x) r
  have m := fun i => rot.fragment (d i x) (z' i) (a x) (g i)
  unfold linear at m
  choose sv se le using m
  exact ⟨t,_,_,glue_coloured (ψ := ψ) (Γ₀ := fun _ => p.val.Γ) (D₀ := fun i => d i p)
    (hF := hf) (flip := flip) (P₁ := rot.rep t x.val) (P₂ := y.val)
    (D₁ := fun i => rot.frame t (d i x)) (D₂ := fun i => d i y)
    (hA₁ := a x) (hA₂ := a y) (a₀ := a₀) le ok same cover⟩

end PaintCost
#print axioms PaintCost.glue
#print axioms PaintCost.glue_uniform
end
end SCG.Hardy
