import HardyGM.TaggedFee
import HardyGM.TangleBounds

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


variable {u₀ : Credit}

theorem Places.hearts (p : Places rot T M u₀ F) (hd : χ.IsDisjoint) (θ : ℕ) :
    Price (origin M u₀ (ColourScheme.Colour hd)) (rot.patch hd)
      (heartClass hd T θ) True (localFee F θ) := by
  intro k Q f Φ b ι V cv a h I A D N w c i Z cost time L z r act bud src e
  have : WellQuasiOrderedLE Φ := h trivial
  exact assemble (p.pull f) a r act src.funds bud src.size e

def settledFee (F : Fare) (θ : ℕ) := tangleFee (localFee F θ) θ

variable [T2Space S] [T2Space Shat]

theorem settled (hd : χ.IsDisjoint) (t : 1 ≤ θ)
    (p : Places rot T M (snapshot w c i) F) (wb : IsWellBehavedPlaces (support T.all))
    (h : Ready (settledFee F θ) P M w c)
    (b : Input w c H D M i Y value ((settledFee F θ).initial w.top) time L z)
    (v : ∀ s x, D.on s x → Settled cap hd (T.part (time x) (z x) (L x)) θ s (H x)) :
    Posted w c D (Records (fun x y => rot.loose (H x) (H y)) time) M
      (i+(settledFee F θ).steps) (priceBy (settledFee F θ) z L) := by
  by_cases e : Nonempty I
  · have := infinite_edges (H e.some)
    have u := Costs.tangles t (rot.compatible hd) (fun _ => inferInstance)
      (C := heartClass hd T θ) (fun _ => wb_hearts hd wb θ)
      (p.hearts hd θ) h (Active.now ..) (b.budget hd) (b.carry hd)
      (fun _ x _ => by
        ext y
        simp [RootedHypergraph.rootSet, ColouredPainting.toPatchwork, Hypergraph.toRooted])
      (fun _ x _ => (H x).toPatchwork_isRobust hd)
      (fun s x d => (v s x d).isolated)
    exact u.rename id (fun _ _ d => d) (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h => Or.imp (Pivot.recover (hd := hd)) id h)
  exact Posted.empty (fun _ x _ => e ⟨x⟩)

end PaintCost
#print axioms PaintCost.Places.hearts
#print axioms PaintCost.settled
end
end SCG.Hardy
