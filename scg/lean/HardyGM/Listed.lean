import HardyGM.Funding
import HardyGM.Borrow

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

structure Listed (D : Wallet P χ) (M : P.Pt → ℕ) (w : Lane)
    (c i : ℕ) (a : O) : Prop where
  main : Metered D.main (Stamped.rel (insideRel χ)) M 2 D.value a
  rim : ∀ r, Posted w c (D.rim r) (Stamped.rel (χ.ΩS r.val).le) M i (D.rate r)

def Wallet.debit (D : Wallet P χ) (f : Base P Q) (c : ℕ) : Wallet Q χ where
  main := D.main.pull f
  rim i := (D.rim i).pull f
  value := D.value
  rate i z := c + D.rate i z

theorem Wallet.debit_allows {t L : ℕ} {s : Q.Pt}
    (h : (D₀.labels t L).Allows (f₀.atP s) x) (c : ℕ) :
    ((D₀.debit f₀ c).labels t (c+L)).Allows s x := by
  refine ⟨?_,?_,?_⟩
  · intro e m k g
    have a := h.two e m k g
    exact ⟨a.1,a.2.trans (Nat.le_add_left ..)⟩
  · intro e m k g
    have a := h.three e m k g
    exact ⟨a.1,a.2.trans (Nat.le_add_left ..)⟩
  intro e m k g
  have a := h.long e m k g
  exact ⟨a.1,Nat.add_le_add_left a.2 _⟩

theorem Listed.balances (h : Listed D₀ M w c i a) (l : ∀ t, M (f₀.atP t) ≤ N t)
    (g : Cargo f₀ M N (w.step (i+1))) :
    ∃ L', Balances (D₀.debit f₀ (w.setup c i)) N 2 a L' := by
  let _ := χ.Φ.finite_longSides.fintype
  let V := Slots.start (I := χ.Φ.longSides) Q (fun _ => κo k)
    (fun _ => ⟨level_lt (Nat.lt_succ_self _),fun _ => Hull.cardinal (Ω_pos _) _⟩)
  refine ⟨V,h.main.pull f₀ l,fun r => ?_⟩
  have a := (Cargo.use f₀ g (h.rim r) (w.monotone (Nat.le_succ _))).cap
  exact a.relax (Nat.zero_le _) (fun _ => le_rfl) (fun _ => le_rfl)

end PaintCost
#print axioms PaintCost.Listed.balances

end
end SCG.Hardy
