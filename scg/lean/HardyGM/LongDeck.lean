import HardyGM.WheelCodes
import HardyGM.ListedCost
import GM.Rows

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

open GM19.TangleDatum
variable [T2Space S] [T2Space Shat] {F₀ : Set S} {Φ₀ : GM19.Frame ↥F₀ᶜ}
  {N₀ Z₀ V₀ : Set ↥F₀ᶜ} {ε : Set ↥F₀ᶜ → Bool}
  {tag₀ : ↥F₀ᶜ → Option ZData}
  {token : α ⊕ α} {D₁ : TangleDatum cap χ} {ξ : Rim.Arrows D₁ β}
  {R₀ : GM19.Slice F₀ D₁} {hX : IsSurface ↥F₀ᶜ} {hC : ConnectedSpace ↥F₀ᶜ}
  {hπ : π.IsWQO} {badge : α} {B₀ : ℕ}

def longDeck (α : Type) (Y : Family P (Stamped β)) (b : ℕ) : Family P (Stamped (Rim.Letter α β)) where
  on s z := ∃ t ∈ codeSet (2*b+3), ∃ v, Y.on s (z.1,v) ∧ z.2 = .inr (t,v)
  grow h := by rintro ⟨t,r,v,p,e⟩;exact ⟨t,r,v,Y.grow h p,e⟩

def longCost (α : Type) (f : Stamped β → ℕ) : Stamped (Rim.Letter α β) → ℕ
  | (_,.inl _) => 0
  | (t,.inr (_,v)) => f (t,v)+12

theorem long_deck (v : Shown P M w.start c) (l : j ≤ w.top)
    (h : Posted w c Y' (Stamped.rel π.le) M i rate) (e : wheelCodes (2*B₀+3) ≤ c) :
    Posted w c (longDeck α Y' B₀) (Stamped.rel (Rim.longOrder α π B₀).le) M (i+2)
      (longCost α rate) := by
  let I := codeSet (2*B₀+3)
  let _ := (finite_codeSet (2*B₀+3)).fintype
  let V : Family P I := ⟨fun _ _ => True,fun _ _ => trivial⟩
  have u : Fintype.card ↥I ≤ c := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (wheel_code_count _).trans e
  have p := Posted.product v l (Posted.finite (i := i) v l u V Eq (fun _ => rfl))
    (h.up (Nat.le_succ _))
  refine p.represent (fun x y => x = (y.2.1,.inr (y.1.val,y.2.2))) ?_ ?_
  · rintro s ⟨t,x⟩ ⟨q,m,y,k,a⟩
    change x = _ at a
    subst x
    refine ⟨(⟨q,m⟩,t,y),⟨trivial,k⟩,rfl,?_⟩
    change max 4 (rate (t,y))+8 ≤ rate (t,y)+12
    omega
  rintro _ _ x y rfl rfl ⟨e,k⟩
  refine Stamped.intro fun b => ⟨_,_,rfl,rfl,congrArg Subtype.val e.symm,?_⟩
  exact Stamped.value k b

end PaintCost
#print axioms PaintCost.long_deck

end
end SCG.Hardy
