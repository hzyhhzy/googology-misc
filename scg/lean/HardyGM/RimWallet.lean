import HardyGM.LongDeck
import HardyGM.Convey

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

namespace Wallet
variable [Nonempty α]

def wheel (D : Wallet P χ) (ℓ : ℕ) (q : α ⊕ α)
    (Y : Family P (Stamped β)) (price : Stamped β → ℕ)
    (hX : IsSurface ↥F₀ᶜ) (hC : ConnectedSpace ↥F₀ᶜ)
    (Φ : GM19.Frame ↥F₀ᶜ) (h : π.IsWQO) (B₀ : ℕ) (badge : α) :
    Wallet P (Rim.scheme χ hX hC Φ h B₀ badge) where
  main := convey (D.cut ℓ q) Rim.inject
  rim _ := longDeck α Y B₀
  value := via D.cutRate Rim.inject
  rate _ := longCost α price

omit [T2Space S] in
theorem wheel_listed (v : Shown P M w.start c) (l : j ≤ w.top)
    (p : D₀.Spent M 2 ℓ token a)
    (h : Posted w c Y' (Stamped.rel π.le) M i rate) (e : wheelCodes (2*B₀+3) ≤ c) :
    Listed (D₀.wheel ℓ token Y' rate hX hC Φ₀ hπ B₀ badge) M w c (i+2) a := by
  refine ⟨convey_cost p Rim.injective ?_,fun r => ?_⟩
  · rintro _ _ (k|k)
    · exact either.left ⟨_,_,rfl,rfl,k⟩
    exact either.right ⟨_,_,rfl,rfl,k⟩
  change Posted w c (longDeck α Y' B₀)
    (Stamped.rel (if Φ₀.isLong r.val then Rim.longOrder α π B₀ else
      QuasiOrder.single (.inl badge)).le) M (i+2) (longCost α rate)
  rw [ite_eq_left (show Φ₀.isLong r.val from r.2.2)]
  exact long_deck v l h e

omit [T2Space S] in
theorem wheel_marks {t L : ℕ} {z : Rim.Letter α β ⊕ Rim.Letter α β} (h : ℓ < t)
    (g : ((Rim.setOfLabels (D₀.labels t L) token (permit Y' rate t L)
      hX hC Φ₀ hπ B₀ badge).main).on s z) :
    ((D₀.wheel ℓ token Y' rate hX hC Φ₀ hπ B₀ badge).labels t (L+12)).main.on s z := by
  obtain ⟨y,⟨⟨a,b⟩,d⟩,_,rfl⟩ := g
  refine ⟨⟨y,⟨a,h,d⟩,rfl⟩,?_⟩
  change D₀.value (t,Function.invFun (Rim.inject (β := β)) (Rim.inject y))+1 ≤ L+12
  rw [Function.leftInverse_invFun Rim.injective _]
  omega

omit [T2Space S] in
theorem wheel_allows {t L : ℕ} (h : ℓ < t)
    {x : ColouredPainting (Rim.scheme χ hX hC Φ₀ hπ B₀ badge)}
    (g : (Rim.setOfLabels (D₀.labels t L) token (permit Y' rate t L)
      hX hC Φ₀ hπ B₀ badge).Allows s x) :
    ((D₀.wheel ℓ token Y' rate hX hC Φ₀ hπ B₀ badge).labels t (L+12)).Allows s x := by
  refine ⟨fun e u i n => wheel_marks h (g.two e u i n),
    fun e u i n => wheel_marks h (g.three e u i n),?_⟩
  intro e u i n
  have v := g.long e u i n
  obtain ⟨f,d,y,⟨k,a⟩,r⟩ := v
  rw [r]
  exact ⟨⟨f,d,y,k,rfl⟩,Nat.add_le_add_right a _⟩

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.wheel_listed
#print axioms PaintCost.Wallet.wheel_allows

end
end SCG.Hardy
