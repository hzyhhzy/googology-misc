import HardyGM.CapAxis
import HardyGM.CapPin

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
variable {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

variable {b₁ : Charge}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

variable {v : List (α ⊕ α)} {v' : List (β ⊕ β)} {q' : α ⊕ α}
  {v₀ : Credit} {fixed : Bool} {rot' : Pivot χ'.Ω3}

open Pins
variable {N₀ : ℕ} {G₀ : ℕ → ℕ → Prop}

variable [T2Space S] [T2Space Shat]

theorem Stamp.capped_sparse {μ : ℕ} [Infinite α] (p : Stamp fixed rot D₀ (q'::v) M u₀)
    (cap : IsCappedSurface S Shat) (level : 2 ≤ j)
    (hN : N₀ ≤ m) (hg : difficulty Shat ≤ m) (hv : χ.Φ.V.ncard ≤ m)
    (hd : χ.IsDisjoint) (cl : IsPaintingClass χ A₀) (safe : Paint.Protected A₀)
    (few : Scarce A₀ N₀ (q'::v))
    (dec : PageSpec fixed N₀ (q'::v).length (child m) (dropCut cap) F)
    (hμ : N₀ ≤ μ) (δ : Rect (span μ) (difficulty Shat) (numCuffs S))
    (old : PageSpec fixed N₀ v.length (child m) (Rect (reach μ)) G) :
    Check (D₀.page A₀) rot.flex M u₀ (sparseFee F G N₀ χ.Φ.V.ncard m) := by
  let C := D₀.page A₀
  let k := branches m
  let l := threshold m
  have m₀ : m ≤ l := threshold_ge m
  have m₁ : m ≤ k := branches_ge m
  have m₂ : k ≤ child m := branches_le m
  have g' := hg.trans (m₁.trans m₂)
  have hl : barrier N₀ ≤ l := threshold_barrier hN
  have h₁ : 8*(l+1) ≤ k := branches_cap m
  have h₂ : lines l ≤ k := by unfold lines;omega
  have vc : numCuffs S ≤ m := (perimeter χ.isSurface χ.Φ).1.trans hv
  obtain ⟨a,b,c,⟨e⟩⟩ := GraphMinor.Surface.classification S χ.isSurface χ.connected
  have z := difficulty_eq (capModel a b c Shat (cap.ofHomeo e.symm)).some
  have ha : a ≤ m := by omega
  have hb : b ≤ m := by omega
  have hc : c ≤ m := (GraphMinor.GM17.ncard_cuffs_of_homeo e).symm.le.trans vc
  have cat : ∀ n ≤ k, Catalogue χ n (tower featureHeight k) :=
    fun _ h => (catalogue e (ha.trans m₁) (hb.trans m₁) (hc.trans m₁) (hv.trans m₁) h).some
  have cuts : ∀ n ≤ k, NarrowCuts cap rot C M u₀ F n (sheets χ.Φ.V.ncard n) :=
    fun _ h => p.narrow_cuts dec level g' ((Nat.mul_le_mul (Nat.add_le_add hv h)
      (sheets_mono hv h)).trans (le_max_right ..)) cl safe few
  have cl' := D₀.stable_page cl
  have r := narrow_rep_repair (n := barrier N₀+1) cl' hd (cuts k le_rfl) (cat k le_rfl) (by omega)
  have d := narrow_dist_repair (n := barrier N₀-1) cl' hd (cuts k le_rfl) (cat k le_rfl) (by omega)
  let ν := min (child m) (reach μ)
  have b₀ : difficulty Shat ≤ ν := le_min g' (δ.1.trans (reach_le μ))
  have i : CapPin cap rot D₀ A₀ fixed v q' N₀ M u₀ k ν G := by
    refine ⟨?_,level,cl,safe,few,p,b₀,hv.trans m₁⟩
    intro j' P' α' S' Shat' _ _ _ χ' M' u₀' rot' D' A' v' cap' l' len g l₀ _ p' y' q r k' Q' f'
    have : T2Space S' := χ'.isSurface.2.1
    have z : ν ≤ reach μ := min_le_right ..
    have g₀ : numCuffs S' ≤ ν := (perimeter χ'.isSurface χ'.Φ).1.trans l₀
    intro I' X'
    exact old cap' l' len (g.trans (min_le_left ..)) (l₀.trans (min_le_left ..))
      ⟨g.trans z,g₀.trans z⟩ p' y' q r f' X'
  have hk := Pins.kind (p.legal _ (List.mem_cons_self ..))
  have hB : rowSize (2*4*5^(2*N₀)) N₀ (numCuffs S) ≤ k :=
    rowSize_le (wheel_radius (t := 4) (m := N₀) hl rfl) (hN.trans m₀) (vc.trans m₀)
  have y := row_repair (C := C) (rot := rot) (u₀ := u₀) (M := M) (cap := cap)
    (n := 4) (m := N₀) (token := q') (F := pinRow G k (2*4*5^(2*N₀)))
    hd hk (cat _ hB) le_rfl le_rfl (fun K hf v =>
      i.ready hd hk hf (v.trans hB) ((Nat.le_add_right ..).trans
        (v.trans (le_min (hB.trans m₂) (reach_row hμ δ.2)))))
  have z' : stageBound m 0 ≤ l := by
    have h : 3*stageBound m 0 ≤ l := (radius_cap le_rfl (Nat.zero_le m)).trans (le_max_left ..)
    omega
  have guard : ∀ x : ColouredPainting χ, Wide cap l x → rot.Firm x := by
    rintro x ⟨rad,a,b⟩
    exact firm rot cap e ha hb ⟨rad,(Nat.cast_le.mpr z').trans_lt a,(Nat.cast_le.mpr z').trans_lt b⟩
  refine fun {k' Q} f => Check.split (C := C.filter (Wide cap l))
    (C' := (kept C).filter (fun x => ¬Wide cap l x)) (D := C) (R := rot.flex)
    (p.toSponsor.pin_high hd hv few r d y hl guard)
    (narrow_low cl' (cat _ h₂) (NarrowCuts.local (cuts _ h₂))) ?_ f
  intro t z L s x u
  exact (em (Wide cap l x)).imp (fun h => ⟨u,h⟩) (fun h => ⟨⟨u,u.2.2⟩,h⟩)



end PaintCost
#print axioms PaintCost.Stamp.capped_sparse

end
end SCG.Hardy
