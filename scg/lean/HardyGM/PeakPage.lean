import HardyGM.PageRule
import HardyGM.StockPrice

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

def heightFee (F : Fare) (θ m : ℕ) : Fare :=
  let A := settledFee F θ
  { joinFee A (2+m) with
    gain := ⟨⟨fun z => A.gain z*6,fun _ _ q => Nat.mul_le_mul_right _ (A.gain.mono q),
      fun n => Nat.mul_pos (A.gain.pos n) (by decide)⟩,A.gain.tame.mul (Tame.const 6)⟩ }

theorem height_uniform {N A : ℕ → ℕ} (a : Costs.Uniform F') (b : Tame N) (g : Tame A) :
    Costs.Uniform (fun p => heightFee (F' p) (N p) (A p)) := by
  have e := settled_uniform a b
  have h := join_uniform e ((Tame.const 2).add g)
  exact ⟨h.margin,h.steps,h.initial,e.gain.mul (TameOn.fixed (Amplifier.const 6 (by decide)))⟩

theorem Sponsor.high_page [T2Space S] [T2Space Shat]
    (w₀ : Sponsor D₀ M u₀) (hd : χ.IsDisjoint) (t : 1 ≤ θ)
    (p : ReadyPlaces rot T M u₀ F) (v : χ.Φ.V.ncard ≤ m)
    (fixes : ∀ t z L s x, ((D₀.page A₀).part t z L).on s x →
      Wide cap B x → Settled cap hd (T.part t z L) θ s x)
    (firm : ∀ x, Wide cap B x → rot.Firm x) :
    Check ((D₀.page A₀).filter (Wide cap B)) rot.flex M u₀ (heightFee F θ m) := by
  intro k Q f I X D N w c i time L z h act a d
  have j₀ : k ≤ w.top := (Nat.le_add_right ..).trans h.room
  have h₀ : (settledFee F θ).initial w.top + (2+m) ≤ c := h.seed
  have h' : Ready (settledFee F θ) Q N w c := ⟨h.seen,h.room,h.start,by omega⟩
  have q := (p.pull f).later (act.up (Nat.le_succ i)) a
  have u := ((w₀.pull f a).active act).stock h.seen j₀ (by omega)
  have p' : Posted w c D (Records (fun x y => rot.loose (X x) (X y)) time)
      N (i+1+(settledFee F θ).steps) (priceBy (settledFee F θ) z (fun x => 6*L x)) := by
    refine settled (cap := cap) hd t q.paid q.wb h' ⟨u,?_,?_,?_,d.clock⟩ ?_
    · intro s x r e g
      obtain ⟨k,y⟩ := Wallet.stock_of hd (D₀ := D₀.pull f) (d.on s x r).1.2.1 g
      exact ⟨k,y.trans (by have := d.pos x; omega)⟩
    · exact fun x => Nat.mul_pos (by decide) (d.pos x)
    · intro s x r
      exact ⟨(Nat.le_add_right ..).trans (d.size s x r),(d.on s x r).1.2.2⟩
    intro s x r
    have d' := d.on s x r
    exact fixes _ _ _ _ _ ((D₀.page A₀).more le_rfl (by have := d.pos x;omega) d'.1) d'.2
  change Posted w c D _ N (i+((settledFee F θ).steps+1)) _
  rw [show i+((settledFee F θ).steps+1) = i+1+(settledFee F θ).steps by omega]
  refine p'.rename id (fun _ _ v => v) ?_ ?_
  · intro s x r
    change (settledFee F θ).gain (z x)*(6*L x) ≤ (settledFee F θ).gain (z x)*6*L x
    rw [Nat.mul_assoc]
  exact fun s x y r _ h => Or.imp (firm (X x) (d.on s x r).2 (X y)) id h

end PaintCost
#print axioms PaintCost.Sponsor.high_page
end
end SCG.Hardy
