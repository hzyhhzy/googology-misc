import HardyGM.Sponsor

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

def Wallet.resting (D : Wallet P χ) (v : List (α ⊕ α)) : Wallet P χ :=
  {D with main := D.main.subset (fun x => sound χ v x.2)}

structure Basis (D : Wallet P χ) (M : P.Pt → ℕ) : Prop where
  same : ∀ s t z y, D.binary.on s z → D.binary.on t y → χ.Ω2.le z.2 y.2
  small : ∃ a ≤ Ω₃, Metered D.ternary (Stamped.rel χ.Ω3.le) M 0 D.triCost a

theorem Basis.pull (a : Basis D₀ M) (f : Base P Q)
    (h : ∀ s, M (f.atP s) ≤ N s) : Basis (D₀.pull f) N := by
  obtain ⟨e,u,t⟩ := a.small
  exact ⟨fun _ _ => a.same _ _,e,u,t.pull f h⟩

theorem Basis.turns (a : Basis D₀ M) (l : 3 ≤ j) : D₀.Turns M 4 := by
  obtain ⟨_,q,b⟩ := a.small
  exact ⟨a.same,b.widen (by decide) q (level_lt (show 3 < j+1 by omega))
    ⟨fun _ => Hull.cardinal (Ω_pos _) _,fun _ => Short.cardinal (j := 3) (by omega)⟩⟩

structure Stays (rot : Pivot χ.Ω3) (D : Wallet P χ) (v : List (α ⊕ α)) : Prop where
  room : ∀ t L, rot.Room (D.labels t L)
  fixed : ∀ x, .inr x ∈ v → ¬rot.active x
  mobile : ∀ t L, rot.Mobile (erase (D.labels t L) v)

theorem Stays.pull (b : Stays rot D₀ v) (f : Base P Q) : Stays rot (D₀.pull f) v :=
  ⟨fun t L => (b.room t L).pull f,b.fixed,fun t L => (b.mobile t L).pull f⟩

def Move (fixed : Bool) (rot : Pivot χ.Ω3) (D : Wallet P χ) (v : List (α ⊕ α)) :=
  if fixed then rot = upright χ.Ω3 ∧ IsOrientableSurface S else Stays rot D v

theorem Move.pull (b : Move fixed rot D₀ v) (f : Base P Q) : Move fixed rot (D₀.pull f) v := by
  cases fixed
  · exact Stays.pull b f
  exact b

structure Stamp (fixed : Bool) (rot : Pivot χ.Ω3) (D : Wallet P χ)
    (v : List (α ⊕ α)) (M : P.Pt → ℕ) (u₀ : Credit) : Prop extends Sponsor D M u₀ where
  legal : Allowed χ v
  base : Basis (D.resting v) M
  move : Move fixed rot D v

theorem Stamp.pull (p : Stamp fixed rot D₀ v M u₀) (f : Base P Q)
    (h : ∀ s, M (f.atP s) ≤ N s) : Stamp fixed rot (D₀.pull f) v N u₀ :=
  ⟨p.toSponsor.pull f h,p.legal,p.base.pull f h,p.move.pull f⟩

theorem Stamp.active (p : Stamp fixed rot D₀ v M u₀) (a : Active u₀ w c i) :
    Stamp fixed rot D₀ v M (snapshot w c i) :=
  ⟨p.toSponsor.active a,p.legal,p.base,p.move⟩

theorem Stamp.live (p : Stamp false rot D₀ [] M u₀) : Live rot D₀ := by
  have g : Stays rot D₀ [] := p.move
  exact fun t L => ⟨g.room t L,fun s x m => g.mobile t L s x ⟨m,by simp [sound]⟩⟩

theorem Stamp.initial (p : Stamp fixed rot D₀ [] M u₀) : Basis D₀ M := by
  have h := p.base
  have eq : D₀.resting [] = D₀ := by
    unfold Wallet.resting
    have e : D₀.main.subset (fun x => sound χ [] x.2) = D₀.main := by
      unfold Family.subset
      cases D₀.main
      simp [sound]
    rw [e]
  rwa [eq] at h

theorem Stamp.charge (p : Stamp fixed rot D₀ [] M u₀) (g : 3 ≤ k)
    (f : Base P Q) (h : ∀ t, M (f.atP t) ≤ N t) (l : ℕ)
    (b : fixed = true → Together A₀) (q : Paint.Protected A₀) :
    Method rot (D₀.incur f l) A₀ N 4 true ∧ Eligible rot (D₀.incur f l) A₀ true := by
  have z : (D₀.incur f l).Turns N 4 :=
    ((p.initial.pull f h).turns g).incur (Base.same Q) l (fun _ => le_rfl)
  cases fixed
  · exact ⟨⟨Or.inr ⟨rfl,p.live.incur f l⟩,fun _ => z,fun _ => q⟩,Or.inr ⟨rfl,p.live.incur f l⟩⟩
  have d : rot = upright χ.Ω3 ∧ IsOrientableSurface S := p.move
  exact ⟨⟨Or.inl ⟨d.1,fun _ => d.2⟩,fun _ => z,fun _ => q⟩,Or.inl (b rfl)⟩

end PaintCost
#print axioms PaintCost.Stamp.charge
end
end SCG.Hardy
