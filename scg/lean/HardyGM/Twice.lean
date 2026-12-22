import HardyGM.Turns
import GM.Double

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

namespace Wallet

def turn (D : Wallet P χ) : Wallet P χ.orient where
  main := {
    on s z := D.main.on s (z.1,Turn.untag z.2)
    grow h e := D.main.grow h e }
  rim i := {
    on s z := (D.rim i).on s (z.1,z.2.1) ∧ z.2.2 = true
    grow h e := ⟨(D.rim i).grow h e.1,e.2⟩ }
  value z := D.value (z.1,Turn.untag z.2)+1
  rate i z := D.rate i (z.1,z.2.1)

abbrev Both (α : Type) := (α × Bool) ⊕ (α × Bool)

def double (x : Stamped (Both α)) := untag (x.1,Turn.mark x.2)

theorem from_double {x y : Stamped (Both α)}
    (e : either (Stamped.rel (insideRel χ)) (Stamped.rel (insideRel χ))
      (double x) (double y)) :
    Stamped.rel (insideRel χ.orient) x y := by
  refine Stamped.intro fun l => Turn.mark_comp ?_
  rcases x with ⟨t,x⟩
  rcases y with ⟨w,y⟩
  unfold double at e
  cases h : Turn.mark x <;> cases g : Turn.mark y <;>
    simp only [h,g,untag] at e <;> cases e
  · rename_i p
    exact either.left (Stamped.value p l)
  rename_i p
  exact either.right (Stamped.value p l)

theorem turned (h : Balances D₀ M d a L₀) :
    Balances D₀.turn M (d+1) (Hessenberg.plus a a) L₀ := by
  constructor
  · have q := h.main.sum h.main
    rw [max_self] at q
    refine q.rename double ?_ ?_ (fun _ _ _ _ _ e => from_double e)
    · rintro s ⟨t,⟨x,_|_⟩|⟨x,_|_⟩⟩ k <;> exact k
    rintro s ⟨t,⟨x,_|_⟩|⟨x,_|_⟩⟩ k <;> exact le_rfl
  intro i
  have q := (h.rim i).relax (Nat.le_succ _) (fun _ => le_rfl) (fun _ => le_rfl)
  refine q.rename (fun z => (z.1,z.2.1)) (fun _ _ h => h.1)
    (fun _ _ _ => le_rfl) ?_
  intro s x y e v p
  exact Stamped.intro fun l => ⟨Stamped.value p l,e.2.trans v.2.symm⟩

theorem turn_allows {t L : ℕ} {B : Set S → Prop} (p : ∀ e, B e → (tilde e).ncard = 3)
    (h : (D₀.labels t L).Allows s x) :
    (D₀.turn.labels t (L+1)).Allows s (x.orient B p) := by
  have q := Turn.allowed p h
  refine ⟨?_,?_,?_⟩
  · intro e m i d
    have l := q.two _ m i d
    exact ⟨l.1,Nat.succ_le_succ l.2⟩
  · intro e m i d
    have l := q.three _ m i d
    exact ⟨l.1,Nat.succ_le_succ l.2⟩
  intro e m i d
  have l := q.long _ m i d
  exact ⟨⟨l.1.1,l.2⟩,l.1.2.trans (Nat.le_succ _)⟩

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.turned
#print axioms PaintCost.Wallet.turn_allows

end
end SCG.Hardy
