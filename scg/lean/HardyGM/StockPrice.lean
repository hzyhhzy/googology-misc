import HardyGM.Basis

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

open Wallet

theorem Sponsor.slot (w' : Sponsor D₀ M (snapshot w c i)) (r : Role χ) :
    Posted w c (D₀.branch r) (Stamped.rel χ.unionLE) M i (D₀.cost r) := by
  rcases r with (_|_)|t
  · refine w'.main.rename (fun z => (z.1,.inl z.2))
      (fun _ _ u => u.1) (fun _ _ _ => le_rfl) ?_
    intro s x y a b v
    refine Stamped.intro fun g => Or.inl ⟨a.2,b.2,?_⟩
    cases Stamped.value v g
    assumption
  · refine w'.main.rename (fun z => (z.1,.inr z.2))
      (fun _ _ u => u.1) (fun _ _ _ => le_rfl) ?_
    intro s x y a b v
    refine Stamped.intro fun g => Or.inr (Or.inl ⟨a.2,b.2,?_⟩)
    cases Stamped.value v g
    assumption
  by_cases l : χ.Φ.isLong t.1
  · simp only [Wallet.branch,Wallet.source,Wallet.cost,dite_eq_left l]
    refine (w'.rim ⟨t.1,t.2,l⟩).rename id
      (fun _ _ u => u.1) (fun _ _ _ => le_rfl) ?_
    intro s x y a b v
    exact Stamped.intro fun g => Or.inr (Or.inr ⟨_,t.2,a.2,b.2,Stamped.value v g⟩)
  have := w.frame c i
  refine (homogeneous ?_ (by omega : 0 < w.setup c i)).priced.enlarge (w.largeAt i) le_rfl
  intro s x y a b
  have k := χ.short_singleton t.1 ⟨t.2,l⟩
  have e : x.2 ∈ (χ.ΩS t.1).E := a.2
  have f : y.2 ∈ (χ.ΩS t.1).E := b.2
  have r : x.2 = y.2 := by rw [k,mem_singleton_iff] at e f; exact e.trans f.symm
  exact Or.inl (Or.inr (Or.inr ⟨_,t.2,e,f,by rw [r];exact (χ.ΩS _).refl _ f⟩))


theorem Sponsor.stock [T2Space S] (w' : Sponsor D₀ M (snapshot w c i))
    (v : Shown P M w.start c) (t : j ≤ w.top) (b : 2 + χ.Φ.V.ncard ≤ c) :
    Posted w c D₀.stock (Stamped.rel χ.unionLE) M (i+1) D₀.price := by
  have : Finite χ.Φ.sides := χ.Φ.finite_sides.to_subtype
  let _ : Fintype (Role χ) := Fintype.ofFinite _
  have l : Fintype.card (Role χ) = 2 + χ.Φ.V.ncard := by
    rw [← Nat.card_eq_fintype_card]
    unfold Role
    rw [Nat.card_sum,Nat.card_coe_set_eq,(perimeter χ.isSurface χ.Φ).2.1,
      Nat.card_eq_fintype_card,Fintype.card_bool]
  have a := Posted.indexed (C := fun _ : Role χ => Stamped α)
    (T := fun _ => Stamped.rel χ.unionLE) (U := D₀.branch) (F := D₀.cost)
    v t (l.trans_le b) w'.slot
  refine a.represent (fun z p => p.2 = z)
    (fun s z h => ⟨⟨Wallet.tag χ z.2,z⟩,h,rfl,le_rfl⟩) ?_
  rintro _ _ x y rfl rfl e
  cases e
  assumption

end PaintCost
#print axioms PaintCost.Sponsor.stock
end
end SCG.Hardy
