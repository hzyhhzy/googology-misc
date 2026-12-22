import HardyGM.PageTag
import GM.GuestOrientation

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

open Pivot.Guests
variable {o : SurfaceOrientation S}

def Wallet.oriented (D : Wallet P χ) (rot : Pivot χ.Ω3) : Wallet P χ.orient :=
  {D.turn with main := D.turn.main.subset (fun z => clean rot z.2)
               value := fun z => D.turn.value z + 4}

theorem Sponsor.oriented (h : Sponsor D₀ M (snapshot w c i)) (v : Shown P M w.start c)
    (l : j ≤ w.top) (rot : Pivot χ.Ω3) :
    Sponsor (D₀.oriented rot) M (snapshot w c (i+1)) := by
  have q : Posted w c D₀.main (Stamped.rel (insideRel χ)) M i D₀.value := h.main
  refine ⟨h.high.trans (w.monotone (Nat.le_succ i)),?_,?_⟩
  · refine (Posted.sum v l q q).rename Wallet.double ?_ ?_
      (fun _ _ _ _ _ e => Wallet.from_double e)
    · rintro s ⟨t,⟨x,_|_⟩|⟨x,_|_⟩⟩ k <;> exact k.1
    rintro s ⟨t,⟨x,_|_⟩|⟨x,_|_⟩⟩ k <;> exact le_rfl
  intro r
  have z := Posted.up (W := w) (c := c) (h.rim r) (Nat.le_succ i)
  refine z.rename (fun z => (z.1,z.2.1)) (fun _ _ h => h.1) (fun _ _ _ => le_rfl) ?_
  intro s x y a b p
  exact Stamped.intro fun l => ⟨Stamped.value p l,a.2.trans b.2.symm⟩

theorem Stays.oriented (w : Stays rot D₀ v) (u : Basis (D₀.resting v) M) :
    Basis ((D₀.oriented rot).resting (Pivot.Guests.double v)) M := by
  have left : ∀ s z, ((D₀.oriented rot).resting (Pivot.Guests.double v)).binary.on s z →
      (D₀.resting v).binary.on s (z.1,z.2.1) ∧ z.2.2 = true := by
    intro s z p
    refine ⟨⟨p.1.1,?_⟩,p.1.2⟩
    intro q i l
    cases l with
    | left l => exact p.2 _ (recorded (z := true) i) (either.left ⟨l,Eq.symm p.1.2⟩)
  have right : ∀ s z, ((D₀.oriented rot).resting (Pivot.Guests.double v)).ternary.on s z →
      (D₀.resting v).ternary.on s (z.1,z.2.1) ∧ z.2.2 = true := by
    intro s z p
    have b : (D₀.resting v).ternary.on s (z.1,z.2.1) := by
      refine ⟨p.1.1,?_⟩
      intro q i l
      cases l with
      | right l => exact p.2 _ (recorded (z := z.2.2) i) (either.right ⟨l,rfl⟩)
    exact ⟨b,p.1.2 (w.mobile z.1 (D₀.triCost (z.1,z.2.1)) s z.2.1 ⟨⟨b.1,le_rfl⟩,b.2⟩)⟩
  constructor
  · intro s t z y p q
    exact ⟨u.same _ _ _ _ (left _ _ p).1 (left _ _ q).1,(left _ _ p).2.trans (left _ _ q).2.symm⟩
  obtain ⟨a,h,g⟩ := u.small
  refine ⟨a,h,g.rename (fun x => (x.1,x.2.1)) (fun _ _ p => (right _ _ p).1) ?_ ?_⟩
  · exact fun _ _ _ => Nat.le_add_right _ 5
  intro s z y p q k
  exact Stamped.intro fun l => ⟨Stamped.value k l,(right _ _ p).2.trans (right _ _ q).2.symm⟩

theorem Stamp.oriented (h : Stamp false rot D₀ v M (snapshot w c i))
    (p : Shown P M w.start c) (l : j ≤ w.top) (o : SurfaceOrientation S) :
    Stamp true (upright χ.orient.Ω3) (D₀.oriented rot) (Pivot.Guests.double v) M (snapshot w c (i+1)) := by
  refine ⟨h.toSponsor.oriented p l rot,?_,Stays.oriented h.move h.base,⟨rfl,⟨o⟩⟩⟩
  intro a e
  obtain ⟨q,r,z,rfl⟩ := record e
  have g := h.legal _ r
  cases q with
  | inl a => exact ⟨g,rfl⟩
  | inr a => exact g

end PaintCost
#print axioms PaintCost.Stamp.oriented

end
end SCG.Hardy
