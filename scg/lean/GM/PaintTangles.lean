import GM.Hearts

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

def infl (x y : ColouredPainting χ) :=
  ∃ v e, IsColouredInflation χ x y v e

def linear (x y : ColouredPainting χ) :=
  ∃ v e, IsColouredLinearInflation χ x y v e

def colours (Y : Family P α) (s : P.Pt) (x : ColouredPainting χ) :=
  ∀ e ∈ x.Γ.E, Y.on s (x.φ e)

def quota (hd : χ.IsDisjoint) (Y : Family P α) : Family P (ColourScheme.Colour hd) where
  on s a := Y.on s a.1
  grow h u := Y.grow h u

theorem quota_paid (hd : χ.IsDisjoint) {Y : Family P α} (y : Paid b0 Y χ.unionLE) :
    Paid b0 (quota hd Y) (· ≤ ·) :=
  y.rename (f := fun x : ColourScheme.Colour hd => x.1)
    (fun _ _ a => a) (fun _ _ _ _ _ u => u)

theorem quota_used (hd : χ.IsDisjoint) {Y : Family P α} {x : ColouredPainting χ}
    (d : colours Y s x) : uses (quota hd Y) s (x.toPatchwork hd) := by
  intro e h
  change Y.on s (x.colour hd e).1
  rw [x.colour_val hd h]
  exact d _ h

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {x : ColouredPainting χ} {hd : χ.IsDisjoint}

def Settled (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint) (L : Family P (Place χ))
    (θ : ℕ) (s : P.Pt) (x : ColouredPainting χ) :=
  ∃ (rad : RadialDrawing cap x.Γ) (tb : TieBreaker rad),
    ∀ o 𝒯, GM10.IsTangle x.Γ.toHypergraph o 𝒯 → θ ≤ o →
      ∃ M : RootedLocation x.Γ, L.on s ⟨hd,x,M⟩ ∧ M.Isolates tb θ o 𝒯

-- Adapted from GraphMinor/GM19/Section9d.lean (theorem_9_2_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem infinite_edges [T2Space S] (x : ColouredPainting χ) : Infinite (Set S) := by
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  obtain ⟨e, he⟩ := x.fits.internally_three_connected.1
  have htw : 1 < (tilde e).ncard := by
    rcases x.Γ.edge_shape e he with h | h <;> rw [h.1] <;> norm_num
  have hfin : (tilde e).Finite := (x.Γ.edge_shape e he).elim (·.2.1) (·.2.1)
  obtain ⟨x, y, -, -, hne⟩ := (one_lt_ncard_iff hfin).1 htw
  have := infinite_of_edge hne
  exact Infinite.of_injective (fun x : S ↦ ({x} : Set S)) singleton_injective

variable [T2Space S] [T2Space Shat]

theorem Settled.isolated (h : Settled cap hd L θ s x) :
    GMT.isolated (hearts hd L θ) θ s (x.toPatchwork hd) := by
  have := infinite_edges x
  obtain ⟨rad,tb,a⟩ := h
  have h3 := x.fits.internally_three_connected
  have d : Incident x := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := exists_edge_incident χ.isSurface h3 rad hv
    exact ⟨c, hc, hvc, fun hvc' ↦ (hc.2.1 hvc').2 hv⟩
  refine ⟨_,inferInstance,tb.lambdaOrder,tb.isTieBreaker χ.isSurface h3,?_⟩
  intro o 𝒯 b e
  obtain ⟨M,m,u⟩ := a o 𝒯 e b
  obtain ⟨new,Q,w,_⟩ := GM18.exists_fresh_isPlaceHeart
    (GM18.toPartialPatchwork (x.toPatchwork hd)) M.isRootedLocation
  exact ⟨M.rooted,Q,⟨fun _ _ => WithBot.coe_ne_bot,M.isRootedLocation⟩,⟨new,w⟩,
    ⟨⟨hd,x,M⟩,⟨m,d⟩,u.ord_lt,⟨new,w⟩⟩,u.toGM18⟩

/-- Uniform rank bound for GM XIX (9.2), including the original painting
labels as well as the extra labels on all arms of all tangle locations. -/
theorem settled_bound (hd : χ.IsDisjoint) (h : 1 ≤ θ)
    {Y : Family P α} (y : Paid b0 Y χ.unionLE) (w : IsWellBehavedPlaces (support L))
    (l : Priced b0 L) {F : Family P (ColouredPainting χ)}
    (u : ∀ s x, F.on s x → colours Y s x)
    (a : ∀ s x, F.on s x → Settled cap hd L θ s x) :
    Paid b0 F infl := by
  by_cases h0 : Nonempty (ColouredPainting χ)
  · have := infinite_edges h0.some
    have m := guardedTangles (D := F) (H := fun x => x.toPatchwork hd) h
      (price_hearts hd l θ) (fun _ => inferInstance) (fun _ => wb_hearts hd w θ)
      (quota_paid hd y) (fun s x d => quota_used hd (u s x d))
      (fun _ _ _ => by
        ext v
        simp [RootedHypergraph.rootSet, ColouredPainting.toPatchwork, Hypergraph.toRooted])
      (fun _ x _ => x.toPatchwork_isRobust hd)
      (fun s x d => (a s x d).isolated)
    exact m.rename (f := id) (fun _ _ t => t) (fun _ _ _ _ _ e => inflation_of_simulated hd e)
  exact Paid.vacuous y.vis _ (fun _ x _ => h0 ⟨x⟩)

#print axioms settled_bound

end Paint

end
end SCG.GMT
