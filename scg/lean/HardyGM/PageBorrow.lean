import HardyGM.FullPage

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

/-- Both reserve frames can be created after fixing the particular
    painting family. Thus the application to a full page has no lower
    assumption on the original frame number. -/
theorem Stamp.deduct [Nonempty α] (p : Stamp fixed rot D₀ v M (snapshot w c i))
    (page : PageSpec fixed N₀ v.length m (fun _ _ => True) F)
    (cap : IsCappedSurface S Shat) (g : difficulty Shat ≤ m) (e : χ.Φ.V.ncard ≤ m)
    (b : fixed = true → Together A₀) (q : Paint.Protected A₀) (r : Scarce A₀ N₀ v)
    (rd : Ready F P M w c) (l : j+2+F.margin ≤ w.top)
    (u : Draw D H (D₀.page A₀) (F.initial w.top) time L z) :
    Posted w c D (Records (fun x y => rot.flex (H x) (H y)) time) M (i+F.steps+2)
      (fun x => F.gain (z x)*L x+7+7) := by
  refine Posted.unload rd.seen (by omega) ?_
  intro Q f N a _ _
  refine Posted.unload (rd.seen.pull f a) (by omega) ?_
  intro R h J d _ _
  have shape := (p.pull f a).pull h d
  have pay := (rd.seen.pull f a).pull h d
  exact page cap (by omega) rfl g e trivial shape b q r (Base.same R)
    H ((D.pull f).pull h) ⟨pay,l,rd.start,rd.seed⟩ (Active.now ..) (fun _ => le_rfl)
    ⟨fun _ _ v => u.on _ _ v,u.pos,fun _ _ v => u.size _ _ v,u.clock⟩

end PaintCost
#print axioms PaintCost.Stamp.deduct

end
end SCG.Hardy
