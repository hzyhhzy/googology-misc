import HardyGM.QuoteRules
import HardyGM.GluePrice
import HardyGM.Height
import GM.PivotFeature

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

open Rates.Features Topology GM11
variable {S' : Type} [TopologicalSpace S'] [T2Space S'] [T2Space S]
  {K : GM19.Drawing S} {ψ : S' → S} {l : List S}
  {a₀ : α} {Γ : GM19.Painting S} {d₀ : FrameData χ.Φ Γ K ψ}
  {hf : IsFeature χ.Φ K} {flip : Set S' → Bool} {m : ℕ}
  {C : Roster P (ColouredPainting χ)}

def stable (C : Roster P (ColouredPainting χ)) :=
  ∀ t z L s x y, (C.part t z L).on s x → aligned χ x y → (C.part t z L).on s y

theorem stable.kept (h : stable C) : stable (kept C) := by
  intro t z L s x y d e
  refine ⟨h _ _ _ _ _ _ d.1 e,?_⟩
  obtain ⟨g,_,v⟩ := e
  unfold sizeAt
  rw [v.V,v.E_eq]
  exact ⟨(Set.ncard_image_le (hs := x.Γ.finite_V)).trans d.2.1,
    (Set.ncard_image_le (hs := x.Γ.finite_edges)).trans d.2.2⟩

structure Catalogue (χ : ColourScheme S α) (n m : ℕ) where
  choices : Set (GM19.Drawing S)
  finite : choices.Finite
  card : choices.ncard ≤ m
  covers : ∀ K, IsFeature χ.Φ K → K.V.ncard + K.E.ncard ≤ n →
    ∃ J ∈ choices, FeatureEquiv χ.Φ J K

theorem catalogue {a b c : ℕ} (e : S ≃ₜ SurfaceModel a b c)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hv : χ.Φ.V.ncard ≤ m) (hn : n ≤ m) :
    Nonempty (Catalogue χ n (tower featureHeight m)) := by
  have := χ.connected
  obtain ⟨U,f,l,r⟩ := common_features χ.isSurface e χ.Φ ha hb hc hv
    ((perimeter χ.isSurface χ.Φ).2.1.le.trans hv) hn
  exact ⟨⟨U,f,l,r⟩⟩

theorem feature_price (cl : stable C) (cat : Catalogue χ n m)
    (W : ColouredPainting χ → GM19.Drawing S → Prop)
    (a : ∀ x K, W x K → IsFeature χ.Φ K ∧ K.V.ncard + K.E.ncard ≤ n ∧ hits K x)
    (h : ∀ x K, W x K → Check (C.filter (hits K)) rot.flex M u₀ F) :
    Check (C.filter (fun x => ∃ K, W x K)) rot.flex M u₀ (joinFee F m) := by
  have : Finite cat.choices := cat.finite.to_subtype
  let V (i : cat.choices) (x : ColouredPainting χ) := ∃ K, W x K ∧ FeatureEquiv χ.Φ i.val K
  have u (i : cat.choices) : Check (C.filter (V i)) rot.flex M u₀ F := by
    by_cases p : ∃ x, V i x
    · obtain ⟨x,K,w,k⟩ := p
      refine fun f => Check.represent (C := C.filter (V i)) (V := C.filter (hits K))
        (R := rot.flex) (S := rot.flex) (h x K w) (aligned χ) ?_
        (fun _ _ _ _ a b => Pivot.back a b) f
      rintro t z L s y ⟨d,H,e,g⟩
      obtain ⟨r,u,k,v⟩ := common g k
      have b := y.isImage_image r u
      exact ⟨_,⟨cl _ _ _ _ _ _ d ⟨r,u,b⟩,(a _ _ e).2.2.image b k v⟩,r,u,b⟩
    exact Check.empty (C := C.filter (V i)) (fun _ _ _ _ _ e => p ⟨_,e.2⟩)
  refine fun {j Q} f => Check.cover (C := C.filter (fun x => ∃ K, W x K)) (R := rot.flex)
    (show Nat.card cat.choices ≤ m from by rw [Nat.card_coe_set_eq];exact cat.card)
    (fun i => C.filter (V i)) u ?_ f
  rintro _ _ _ _ x ⟨d,K,b⟩
  obtain ⟨v,r,_⟩ := a x K b
  obtain ⟨J,g,k⟩ := cat.covers K v r
  exact ⟨⟨J,g⟩,d,K,b,k⟩

end PaintCost
#print axioms PaintCost.catalogue
#print axioms PaintCost.feature_price
end
end SCG.Hardy
