import HardyGM.ArcPieces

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

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

variable {Kc : GM19.Drawing S} [Nonempty α]

-- Adapted from GraphMinor/GM19/Section5r.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
theorem narrow_shape (hcross : IsCutShape cap χ.Φ x.Γ n Kc)
    (ih : ShortLocal cap rot C M u₀ F n (sheets χ.Φ.V.ncard n)) :
    Check (target C Kc) rot.flex M u₀ (nextFee F χ.Φ.V.ncard n) := by
  let A := available C
  have vn : Kc.V.ncard ≤ n := (Nat.le_add_right ..).trans hcross.size
  let a₀ := Classical.arbitrary α
  have hS := χ.isSurface
  have := χ.connected
  have : ConnectedSpace Shat := cap.connected
  have hF := hcross.feature
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hF.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  have hKbd : Kc.U ∩ bd S ⊆ Kc.V := by
    rintro x ⟨hx, hxb⟩
    by_contra hxV
    have hm : x ∈ Kc.U \ Kc.V := ⟨hx, hxV⟩
    exact disjoint_left.1 (hF.no_border_edges _ (GM20.mem_arcComponentsIn_pathComponentIn hm)) (mem_pathComponentIn_self hm) hxb
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet, hsimple⟩ := GraphMinor.GM19.cutSimpler S Shat cap Kc hS hcross.lines hKne hKbd hcross.form
  have copies' := copies hF hcross.size hY hψ
  have : Finite (ConnectedComponents Y) := copies'.finite
  let y : ConnectedComponents Y → Y := fun c ↦ (ConnectedComponents.surjective_coe c).choose
  have hy : ∀ c, (ConnectedComponents.mk (y c) : ConnectedComponents Y) = c :=
    fun c ↦ (ConnectedComponents.surjective_coe c).choose_spec
  let Z : ConnectedComponents Y → Type := fun c ↦ connectedComponent (y c)
  let ψ₁ : ∀ c, Z c → S := fun c x ↦ ψ x.1
  have : ∀ c, Nonempty (Z c) := fun c ↦ ⟨⟨y c, mem_connectedComponent⟩⟩
  have D : ∀ c, ∀ u : within Kc A, FrameData χ.Φ u.val.Γ Kc (ψ₁ c) := fun c u ↦
    frameData_of_cut hS u.val.fits u.2.2.1 hcross.lines hY hψ hsheet (y c)
  have hAn : ∀ u : within Kc A, IsAnchored u.val.Γ Kc := fun u ↦ by
    obtain ⟨F₀, -, -, hform⟩ := hcross.form
    exact isAnchored_of_form hform u.2.2.1 u.2.2.2
  have hC : IsCover Kc ψ₁ := by
    refine ⟨fun x ↦ ?_, fun c c' x x' hxy hoff ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := hψ.2.1 x
      refine ⟨(z : ConnectedComponents Y), ⟨z, ?_⟩, rfl⟩
      exact ConnectedComponents.coe_eq_coe'.1 (hy _).symm |> fun h ↦ h
    · have heq : x.1 = x'.1 := hψ.2.2.1 hoff (fun hK' ↦ hoff (hxy ▸ hK')) hxy
      have hc : c = c' := by
        have h₁ : (ConnectedComponents.mk x.1 : ConnectedComponents Y) = c :=
          (ConnectedComponents.coe_eq_coe'.2 x.2).trans (hy c)
        have h₂ : (ConnectedComponents.mk x'.1 : ConnectedComponents Y) = c' :=
          (ConnectedComponents.coe_eq_coe'.2 x'.2).trans (hy c')
        rw [← h₁, ← h₂, heq]
      subst hc
      exact congrArg (Sigma.mk c) (Subtype.ext heq)
  have w : ∀ c, SheetBound (ψ₁ c) (sheets χ.Φ.V.ncard n) :=
    fun c => copies'.uniform (connectedComponent (y c))
  refine fun {j Q} f => Check.more (C := target C Kc) (R := rot.flex)
    (target_price (K := Kc) (C := C) (rot := rot) (fun p => ?_)) (glue_less vn) f
  refine fun g => glue (rot := rot) (C := C) (Y := Z) hF a₀ hC p D hAn copies'.count w ?_ g
  intro c flip test
  have frag := (D c p).pull.frag
  obtain ⟨Shat₁, t₁, ⟨cap₁⟩⟩ := exists_cappedSurface _ _ frag.isSurface frag.connected rfl
  obtain ⟨_,_,_,form⟩ := hcross.form
  exact ih Kc _ hF vn (w c) p (D c) hAn a₀ flip test cap₁
    (Or.inl (difficulty_lt (hsimple (y c) Shat₁ cap₁)))
    ((narrow_of_form form).delta hS Kc.isClosed_U hY hψ (y c))

-- Adapted from GraphMinor/GM19/Section5oProved.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
theorem narrow_cross (hcross : IsCrossLine χ.Φ x.Γ n Kc)
    (ih : ShortLocal cap rot C M u₀ F n (sheets χ.Φ.V.ncard n)) :
    Check (target C Kc) rot.flex M u₀ (nextFee F χ.Φ.V.ncard n) := by
  let A := available C
  have vn : Kc.V.ncard ≤ n := (Nat.le_add_right ..).trans hcross.size
  let a₀ := Classical.arbitrary α
  have hS := χ.isSurface
  have := χ.connected
  obtain ⟨s, t, hst, hbd, hl, hne⟩ := hcross.line
  obtain ⟨Y, tY, t2Y, ψ, hY, hcY, hψ, hsheet, a, b, c, h₁, h₂⟩ := exists_cross_cut hS hst hbd hl hne
  let y₀ : Y := Classical.arbitrary Y
  have hF := hcross.feature
  let ψ₁ : connectedComponent y₀ → S := fun x ↦ ψ x.1
  have : Nonempty (connectedComponent y₀) := ⟨⟨y₀, mem_connectedComponent⟩⟩
  have D : ∀ x : within Kc A, FrameData χ.Φ x.val.Γ Kc ψ₁ := fun q ↦
    frameData_of_cut hS q.val.fits q.2.2.1 hcross.lines hY hψ hsheet y₀
  have hAn : ∀ x : within Kc A, IsAnchored x.val.Γ Kc := by
    intro q
    have u : s ∈ Kc.U ∩ bd S := hbd ▸ mem_insert _ _
    have w : t ∈ Kc.U ∩ bd S := hbd ▸ mem_insert_of_mem _ rfl
    exact isAnchored_of_line hl (q.2.2.1 ⟨q.val.Γ.bd_subset u.2,u.1⟩).1
      (q.2.2.1 ⟨q.val.Γ.bd_subset w.2,w.1⟩).1
  have hC : IsCover Kc (fun _ : Unit ↦ ψ₁) := by
    refine ⟨fun x ↦ ?_, fun _ _ x y hxy hoff ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := hψ.2.1 x
      exact ⟨(), ⟨y, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩, rfl⟩
    · have : x.1 = y.1 := hψ.2.2.1 hoff (fun hK' ↦ hoff (hxy ▸ hK')) hxy
      exact congrArg (Sigma.mk ()) (Subtype.ext this)
  have copies' := copies hF hcross.size hY hψ
  have w : SheetBound ψ₁ (sheets χ.Φ.V.ncard n) := copies'.uniform (connectedComponent y₀)
  have l : Nat.card Unit ≤ sheets χ.Φ.V.ncard n := by simp [sheets]
  refine fun {j Q} f => Check.more (C := target C Kc) (R := rot.flex)
    (target_price (K := Kc) (C := C) (rot := rot) (fun p => ?_)) (glue_less vn) f
  refine fun g => glue (rot := rot) (C := C) (Y := fun _ : Unit => connectedComponent y₀)
    hF a₀ hC p (fun _ => D) hAn l (fun _ => w) ?_ g
  intro _ flip test
  have frag := (D p).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩,⟨hh⟩,hlt⟩ := capped_fragment cap frag.isSurface frag.connected h₁ h₂
  refine ih Kc _ hF vn w p D hAn a₀ flip test cap₁ (Or.inr ⟨difficulty_same hh,hlt,?_⟩) (by omega)
  intro o
  exact isOrientable_of_homeo h₁.some (modelOrientation a b c
    (isOrientable_of_homeo h₂.some.symm (isOrientable_of_homeo (homeoComponent y₀) o)))

theorem narrow_low (cl : stable C) (cat : Catalogue χ (lines n) (tower featureHeight m))
    (ih : ShortLocal cap rot C M u₀ F (lines n) (sheets χ.Φ.V.ncard (lines n))) :
    Check ((kept C).filter (fun x => ¬Wide cap n x)) rot.flex M u₀
      (lowFee F χ.Φ.V.ncard n m) := by
  let W (x : ColouredPainting χ) (K : GM19.Drawing S) :=
    IsCrossLine χ.Φ x.Γ (lines n) K ∨ IsCutShape cap χ.Φ x.Γ (lines n) K
  have cost (x K) (g : W x K) :
      Check (target C K) rot.flex M u₀ (nextFee F χ.Φ.V.ncard (lines n)) := by
    rcases g with g|g
    · exact narrow_cross g ih
    exact narrow_shape g ih
  have d (x K) (g : W x K) :
      IsFeature χ.Φ K ∧ K.V.ncard+K.E.ncard ≤ lines n ∧ hits K x := by
    rcases g with g|g
    · exact ⟨g.feature,g.size,cross_hits g⟩
    exact ⟨g.feature,g.size,g.inter,g.two⟩
  refine fun {k Q} f => Check.sub (C := (kept C).filter (fun x => ∃ K, W x K))
    (C' := (kept C).filter (fun x => ¬Wide cap n x)) (R := rot.flex)
    (feature_price cl.kept cat W d cost) ?_ f
  intro t z L s x e
  refine ⟨e.1,?_⟩
  rcases not_wide cap e.2 with ⟨K,g⟩|⟨K,g⟩
  · exact ⟨K,.inl g⟩
  exact ⟨K,.inr ⟨g.feature,g.size.trans (by unfold lines;omega),g.inter,g.lines,g.two,g.form⟩⟩


end PaintCost
#print axioms PaintCost.narrow_low

end
end SCG.Hardy
