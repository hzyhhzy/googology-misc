import HardyGM.Bridge
import HardyGM.Twice
import HardyGM.Prior
import GM.Direct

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

def Transit (rot : Pivot χ.Ω3) (D : Wallet P χ) (A : Set (ColouredPainting χ))
    (M : P.Pt → ℕ) (W : Load) (τ : StepRate) (γ : O) :=
  ∃ k, Invoice (D.rosterFor A W) rot.flex M γ (W.opening τ) k ∧
    ∀ t, k t ≤ 2*W.factor τ t

theorem Transit.check (p : Transit rot D₀ A₀ M W' τ γ) (b : Bridge W W' τ ℓ)
    (v : ProjectionLaw u τ) (r : Cargo f₀ M N γ) :
    Check (kept ((prepaid (D₀.rosterFor A₀ W') (fun t => u (W.space τ ℓ t))).pull f₀))
      rot.flex N u₀ Rotated.blank := by
  obtain ⟨k,h,l⟩ := p
  refine fun {_ _} f => Check.sub (C' := kept ((prepaid (D₀.rosterFor A₀ W')
    (fun t => u (W.space τ ℓ t))).pull f₀))
    (Invoice.imported h (v' := fun t => u (W.space τ ℓ t)) r le_rfl ?_)
    (fun _ _ _ _ _ w => w.1) f
  exact fun t => (Nat.add_le_add_left (l t) _).trans (b.fees v t)

theorem Prior.simple [Nonempty α] (p : Prior j τ γ)
    (g : due cap χ L₀ a triples ≤ γ) (v : Scene cap χ W j d triples)
    (h : Balances D₀ M d a L₀) (m : Method rot D₀ A₀ M d triples)
    (e : Eligible rot D₀ A₀ triples) :
    Transit rot D₀ A₀ M W τ γ :=
  ⟨_,(p g v h m e).enlarge g le_rfl,fun _ => Nat.le_mul_of_pos_left _ (by decide)⟩

theorem Prior.turn [Nonempty α] (p : Prior j τ γ)
    (g : due cap χ L₀ (Hessenberg.plus a a) false ≤ γ)
    (v : Scene cap χ W j (d+1) false) (h : Balances D₀ M d a L₀) :
    Transit rot D₀ A₀ M W τ γ := by
  obtain ⟨B,z,o⟩ := Turn.direct χ
  have u : Scene cap χ.orient W j (d+1) false := ⟨v.ready,v.genus,v.cuffs,v.positive⟩
  have x := p (χ := χ.orient) (L := L₀) (rot := upright _) g u (Wallet.turned h)
    ⟨Or.inl ⟨rfl,by simp⟩,by simp,by simp⟩ (Or.inl o)
  refine ⟨fun t => W.factor τ t*2,?_,fun _ => (Nat.mul_comm ..).le⟩
  refine invoice_grow (x.enlarge (show due cap χ.orient L₀ (Hessenberg.plus a a) false ≤ γ from g)
    le_rfl) (fun x y => x.orient (B x) (z x) = y) ?_ ?_
  · rintro s t i L x ⟨_,k,e,w,b⟩
    exact ⟨_,⟨Set.mem_range_self x,Wallet.turn_allows (z x) k,e,w,b⟩,rfl⟩
  rintro x y _ _ rfl rfl a
  obtain ⟨i,l,d⟩ := upright_linear a
  exact rot.of_linear ⟨i,l,d.of_orient⟩

theorem descent (h : difficulty Shat' < difficulty Shat) :
    due cap' χ' L' (Hessenberg.plus a a) false ≤ phase cap χ L₀ a false := by
  refine (ticket_mono _ _ (Order.succ_le_iff.mpr
    (show level cap' χ' L' < level cap χ L₀ from Slots.genus h))).trans ?_
  apply add_le_add_left
  exact internal_mono (reserve_smaller h le_rfl).le

end PaintCost
#print axioms PaintCost.Prior.turn
#print axioms PaintCost.Transit.check

end
end SCG.Hardy
