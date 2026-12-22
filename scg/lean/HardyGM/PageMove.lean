import HardyGM.PageRule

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

def Translate (D : Wallet P χ) (D' : Wallet P χ') (mv : α ⊕ α → β ⊕ β) :=
  ∀ s t L b, (D'.labels t L).main.on s b ↔ ∃ c, (D.labels t L).main.on s c ∧ mv c = b

theorem Translate.source (y : Translate D₀ D' mv) {x : Stamped (β ⊕ β)} (m : D'.main.on s x) :
    ∃ c : α ⊕ α, D₀.main.on s (x.1,c) ∧ D₀.value (x.1,c) ≤ D'.value x ∧ mv c = x.2 := by
  obtain ⟨c,⟨r,p⟩,f⟩ := (y s x.1 (D'.value x) x.2).mp ⟨m,le_rfl⟩
  exact ⟨c,r,p,f⟩

theorem Translate.priced (y : Translate D₀ D' mv) (r : Recode χ χ' mv)
    (u : Sponsor D₀ M u₀) :
    Priced D'.main (Stamped.rel (insideRel χ')) u₀.rank M u₀.reserve D'.value := by
  refine u.main.represent (fun x y => mv y.2 = x.2 ∧ y.1 = x.1) ?_ ?_
  · intro s x m
    obtain ⟨c,h,l,g⟩ := y.source m
    exact ⟨(x.1,c),h,⟨g,rfl⟩,l⟩
  rintro x y a b ⟨i,h⟩ ⟨k,t⟩ v
  refine Stamped.intro fun l => ?_
  rw [← i,← k]
  exact r.mono (Stamped.value v (by rwa [h,t]))

theorem Translate.basis [Nonempty α] (y : Translate D₀ D' mv) (r : Recode χ χ' mv)
    (u : Basis (D₀.resting v) M) : Basis (D'.resting (v.map mv)) M := by
  have left : ∀ s x, (D'.resting (v.map mv)).binary.on s x →
      ∃ c, (D₀.resting v).binary.on s (x.1,c) ∧ r.two c = x.2 := by
    intro s x h
    obtain ⟨a,m,_,e⟩ := y.source h.1
    have g := r.back (a := a) (v := v) (e.symm ▸ h.2)
    cases a with
    | inl a => rw [r.left] at e;exact ⟨a,⟨m,g⟩,Sum.inl.inj e⟩
    | inr a => rw [r.right] at e;cases e
  have right : ∀ s x, (D'.resting (v.map mv)).ternary.on s x →
      ∃ c, (D₀.resting v).ternary.on s (x.1,c) ∧ D₀.triCost (x.1,c) ≤ D'.triCost x ∧
        r.three c = x.2 := by
    intro s x h
    obtain ⟨a,m,l,e⟩ := y.source h.1
    have g := r.back (a := a) (v := v) (e.symm ▸ h.2)
    cases a with
    | inl a => rw [r.left] at e;cases e
    | inr a => rw [r.right] at e;exact ⟨a,⟨m,g⟩,l,Sum.inr.inj e⟩
  constructor
  · intro s t x z a b
    obtain ⟨i,p,e⟩ := left _ _ a
    obtain ⟨j,q,f⟩ := left _ _ b
    rw [← e,← f]
    exact r.le₂.mpr (u.same _ _ _ _ p q)
  obtain ⟨a,b,v₀⟩ := u.small
  let I := Function.invFun r.three
  have e : Function.LeftInverse I r.three := Function.leftInverse_invFun r.inj3
  refine ⟨a,b,v₀.rename (fun x => (x.1,I x.2)) ?_ ?_ ?_⟩
  · intro s x m
    obtain ⟨i,p,_,g⟩ := right _ _ m
    rwa [← g,e i]
  · intro s x m
    obtain ⟨i,p,z,g⟩ := right _ _ m
    change D₀.triCost (x.1,I x.2) ≤ D'.triCost x
    rwa [← g,e i]
  intro s x z m l a
  obtain ⟨i,p,_,g⟩ := right _ _ m
  obtain ⟨j,q,_,f⟩ := right _ _ l
  rw [← g,e i,← f,e j] at a
  refine Stamped.intro fun h => ?_
  rw [← g,← f]
  exact r.le₃.mpr (Stamped.value a h)

theorem Translate.stays (y : Translate D₀ D' mv) (r : Recode χ χ' mv)
    (z : rot.Extends rot'.toMotion r.three) (a : Stays rot D₀ v) :
    Stays rot' D' (v.map mv) := by
  have e : ∀ t L s b, (D'.labels t L).tri.on s b →
      ∃ c, (D₀.labels t L).tri.on s c ∧ r.three c = b := by
    intro t L s b m
    obtain ⟨x,k,t⟩ := (y s t L _).mp m
    cases x with
    | inl x => rw [r.left] at t; cases t
    | inr x => exact ⟨x,k,Sum.inr.inj ((r.right _).symm.trans t)⟩
  refine ⟨?_,?_,?_⟩
  · intro t L s b m u
    obtain ⟨x,k,rfl⟩ := e _ _ _ _ m
    obtain ⟨p,g,v⟩ := a.room t L s x k ((z x).1.mp u)
    refine ⟨p,g,(y s t L _).mpr ⟨_,v,?_⟩⟩
    rw [r.right,(z x).2]
  · intro x m
    obtain ⟨b,k,t⟩ := List.mem_map.mp m
    cases b with
    | inl b => rw [r.left] at t; cases t
    | inr b =>
      rw [r.right] at t
      rw [← Sum.inr.inj t,(z b).1]
      exact a.fixed _ k
  rintro t L s b ⟨m,u⟩
  obtain ⟨x,k,rfl⟩ := e _ _ _ _ m
  refine (z x).1.mpr (a.mobile t L s x ⟨k,r.back ?_⟩)
  rw [r.right]
  exact u

end PaintCost
#print axioms PaintCost.Translate.basis
end
end SCG.Hardy
