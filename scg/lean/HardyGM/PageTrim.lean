import HardyGM.PageMove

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

variable {D' : Wallet P χ'} {mv : α ⊕ α → β ⊕ β}

def Wallet.trimmed (D : Wallet P χ) (q : α ⊕ α) : Wallet P χ :=
  {D with main := D.cut 0 q, value := D.cutRate}

theorem trim_sound {z : Stamped (α ⊕ α)}
    (p : ((D₀.trimmed q').resting v).main.on s z) :
    (D₀.resting (q' :: v)).main.on s z := by
  refine ⟨p.1.1,?_⟩
  intro q h
  rcases List.mem_cons.mp h with rfl|a
  · exact p.1.2.2
  exact p.2 _ a

theorem Basis.trim (p : Basis (D₀.resting (q' :: v)) M) :
    Basis ((D₀.trimmed q').resting v) M := by
  obtain ⟨a,u,t⟩ := p.small
  refine ⟨fun s t z y h g => p.same s t z y (trim_sound h) (trim_sound g),
    a,u,t.rename id ?_ ?_ (fun _ _ _ _ _ h => h)⟩
  · exact fun _ _ h => trim_sound h
  exact fun _ _ _ => Nat.le_succ _

theorem Stays.trim (p : Stays rot D₀ (q' :: v)) :
    Stays rot (D₀.trimmed q') v := by
  refine ⟨?_,fun _ h => p.fixed _ (List.mem_cons_of_mem _ h),?_⟩
  · rintro t L s x ⟨⟨h,i,d⟩,g⟩ u
    change D₀.value (t,.inr x)+1 ≤ L at g
    obtain ⟨z,w,k,b⟩ := p.room t (L-1) s x ⟨h,by omega⟩ u
    change D₀.value (t,.inr (rot.act z x)) ≤ L-1 at b
    refine ⟨z,w,⟨k,i,?_⟩,show D₀.value (t,.inr (rot.act z x))+1 ≤ L by omega⟩
    intro m
    cases m with
    | right m =>
      exact p.fixed _ (List.mem_cons_self ..) ((rot.compat _ _ m).1.mpr ((rot.stays _ _).mpr u))
  rintro t L s x ⟨⟨⟨m,_,d⟩,b⟩,i⟩
  refine p.mobile t L s x ⟨⟨m,(Nat.le_succ _).trans b⟩,?_⟩
  intro y h
  rcases List.mem_cons.mp h with rfl|e
  · exact d
  exact i y e

theorem Stamp.trim (p : Stamp fixed rot D₀ (q' :: v) M u₀) :
    Stamp fixed rot (D₀.trimmed q') v M u₀ := by
  refine ⟨⟨p.high,p.main.rename id (fun _ _ h => h.1) (fun _ _ _ => Nat.le_succ _)
    (fun _ _ _ _ _ h => h),p.rim⟩,fun _ h => p.legal _ (List.mem_cons_of_mem _ h),p.base.trim,?_⟩
  cases fixed
  · exact Stays.trim p.move
  exact p.move

end PaintCost
#print axioms PaintCost.Stamp.trim
end
end SCG.Hardy
