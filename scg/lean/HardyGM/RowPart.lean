import HardyGM.RowRate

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

def atUnion (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint) (D : Wallet P χ)
    (A : Set (ColouredPainting χ)) (W : Load) (τ : StepRate) (u : Amplifier) (ℓ : ℕ)
    (q : α ⊕ α) (Y : Family P (Stamped β)) (rate : Stamped β → ℕ)
    (π : QuasiOrder β) (V : Set ↥F₀ᶜ) (b : ℕ) (time z L : I → ℕ)
    (X : I → Labelled χ β) : Family P I where
  on s x := ∃ r : Rim.Chart cap χ π F₀ b,
    ReadChart D A W τ u ℓ q Y rate V s r (time x) (z x) (L x) ∧ r.view hd = X x
  grow e := by
    rintro ⟨r,a,h⟩
    exact ⟨r,a.grow e,h⟩

theorem WheelContext.atUnion [Infinite α]
    (h : WheelContext cap D₀ A₀ W τ u ℓ token M γ a w c i Y' rate π B₀ n)
    (hd : χ.IsDisjoint) (f : V₀.Finite) (v : V₀.ncard ≤ n)
    (p : modesBound n B₀ ≤ c) :
    Posted w c (PaintCost.atUnion cap hd D₀ A₀ W τ u ℓ token Y' rate π V₀ B₀ time z L X)
      (Records (PaintCost.compare rot π X) time) M (i+6+n+1)
      (fun x => compareFee (z x) (L x+12)+8*n+5) := by
  let C : Family P (I × Rim.Chart cap χ π F₀ B₀) :=
    ⟨fun s x => ReadChart D₀ A₀ W τ u ℓ token Y' rate V₀ s x.2 (time x.1) (z x.1) (L x.1),
      fun e u => u.grow e⟩
  have a' := h.charts (D := C) (X₀ := Prod.snd) (time := fun x => time x.1)
    (L := fun x => L x.1) (z := fun x => z x.1) hd f v p (fun _ _ e => e)
  refine a'.represent (fun x y => y.1 = x ∧ y.2.view hd = X x) ?_ ?_
  · rintro s x ⟨r,a,b⟩
    exact ⟨(x,r),a,⟨rfl,b⟩,le_rfl⟩
  rintro _ _ _ _ ⟨rfl,x⟩ ⟨rfl,y⟩ (q|q)
  · left
    unfold PaintCost.compare
    rw [← x,← y]
    exact rot.rigid_outline q
  exact Or.inr q

theorem RimRate.rows [Infinite α] (g : RimRate cap D₀ A₀ W τ u ℓ token M γ a u₀ n)
    (hd : χ.IsDisjoint) (hF : IsFeature χ.Φ K) (v : K.V.ncard + K.E.ncard ≤ n)
    (put : ∀ t z L s x, (C.part t z L).on s x → Received D₀ A₀ W τ u ℓ t z L s x) :
    Places rot (rowRoster cap hd C token K B₀) M u₀ (rowFee n B₀) := by
  intro k Q f β π p I X D N w c i Y rate time L z h act amount q
  by_cases u₁ : ∃ D : TangleDatum cap χ, Nonempty (Row D (Rim.label token) K B₀)
  case neg =>
    apply Posted.empty
    intro s x o
    obtain ⟨d,_,r,_⟩ := q.place s x o
    exact u₁ ⟨d,⟨r⟩⟩
  obtain ⟨d,⟨r⟩⟩ := u₁
  have hprop : K.IsProper := by
    rintro x ⟨hxb, hxU⟩
    exfalso
    exact disjoint_left.mp r.T_inter ((r.slice rfl).bd_sub_T hxb) hxU
  have : ConnectedSpace S := χ.connected
  have hR : K.R.Finite := GM07.finite_regions_of_isProper χ.isSurface hprop
  let R := sUnion '' 𝒫 K.R
  have : Finite ↥R := (hR.finite_subsets.image sUnion).to_subtype
  have s₀ : wheelCodes (2*B₀+3) + modesBound n B₀ + 2^(12*n+1)+1 ≤ c := h.seed
  have s₁ : modesBound n B₀ ≤ c := (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans s₀))
  have s₂ : 2^(12*n+1) ≤ c := (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans s₀)
  have size : Nat.card ↥R ≤ c := (row_count χ.isSurface hF hR g.vertices v).trans s₂
  let V (x : ↥R) := (Subtype.val : ↥x.valᶜ → S) ⁻¹' K.V
  let U (x : ↥R) := atUnion cap hd (D₀.pull f) A₀ W τ u ℓ token Y rate π (V x) B₀ time z L X
  have price : ∀ x, Posted w c (U x) (Records (PaintCost.compare rot π X) time) N (i+6+n+1)
      (fun x => compareFee (z x) (L x+12)+8*n+5) := by
    intro x
    obtain ⟨fin,b⟩ := singleSheet x.valᶜ K.V K.finite_V
    rw [Nat.mul_one] at b
    exact (g.context f h act amount p q.paid).atUnion hd fin (b.trans
      ((Nat.le_add_right ..).trans v)) s₁
  have t := Posted.cover (D := D) h.seen ((Nat.le_add_right ..).trans h.room) size price (by
    intro s x o
    obtain ⟨U₀,a₀,r',e⟩ := q.place s x o
    let l : ↥R := ⟨r'.T,_,sep_subset _ _,r'.T_eq.symm⟩
    refine ⟨l,?_⟩
    have p₀ := q.used s x o
    generalize eqX : X x = Y₀ at e p₀
    obtain ⟨Y₀,ξ⟩ := Y₀
    change Y₀ = _ at e
    subst Y₀
    let y : Rim.Chart cap χ π l.val B₀ := ⟨U₀,r'.slice rfl,ξ,r'.hb,
      fun A h => q.valid _ _ (p₀ A h).1⟩
    exact ⟨y,⟨(put _ _ _ _ _ a₀).pull,r'.cov,p₀,Rim.limits r' rfl⟩,eqX.symm⟩)
  apply Posted.grow t
  · change i+6+n+1+1 ≤ i+(6+n+1+1)
    omega
  exact fun x => row_gain (q.pos x)

end PaintCost
#print axioms PaintCost.RimRate.rows
end
end SCG.Hardy
