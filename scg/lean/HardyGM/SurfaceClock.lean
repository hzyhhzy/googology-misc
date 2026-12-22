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

def Wallet.page (D : Wallet P χ) (A : Set (ColouredPainting χ)) :
    Roster P (ColouredPainting χ) where
  all := { on _ x := x ∈ A, grow := fun _ h => h }
  part t z L := {
    on s x := x ∈ A ∧ (D.labels t L).Allows s x ∧ sizeAt z x
    grow := by
      intro s s' x h a
      exact ⟨a.1,((D.labels t L).accepted A).grow h ⟨a.1,a.2.1⟩ |>.2,a.2.2⟩ }
  forget := fun h => h.1
  more := by
    rintro _ _ _ _ _ i j _ _ ⟨h,e,k,l⟩
    exact ⟨h,Wallet.raise j e,k.trans i,l.trans i⟩

theorem Wallet.stable_page [T2Space S] (D : Wallet P χ) (h : IsPaintingClass χ A₀) :
    stable (D.page A₀) := by
  rintro t z L s x y ⟨k,d,a⟩ p
  obtain ⟨g,u,v⟩ := p
  exact ⟨h.image_mem x k _ _ u v,d.image u v,aligned_size a ⟨g,u,v⟩⟩

def growthFee (τ : StepRate) (z : ℕ) :=
  200*τ.total (100*(2*z+10))+200

theorem growth_tame (τ : StepRate) : Tame (growthFee τ) :=
  ((Tame.const 200).mul (τ.total_tame.comp ((Tame.const 100).mul
    (((Tame.const 2).mul Tame.var).add (Tame.const 10))))).add (Tame.const 200)

theorem growth_mono (τ : StepRate) : Monotone (growthFee τ) :=
  fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ (τ.total_mono
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)))) _

def pageFee (τ : StepRate) (m : ℕ) : Fare where
  margin := 5
  steps := 4
  initial := ⟨⟨fun n => m+n+1,fun _ _ g =>
    Nat.add_le_add_right (Nat.add_le_add_left g _) _,fun _ => Nat.succ_pos _⟩,
    ((Tame.const m).add Tame.var).add (Tame.const 1)⟩
  gain := ⟨⟨fun z => growthFee τ z * (z+2)+19,
    fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul (growth_mono τ h)
      (Nat.add_le_add_right h _)) _,fun _ => by omega⟩,
    ((growth_tame τ).mul (Tame.var.add (Tame.const 2))).add (Tame.const 19)⟩

theorem page_uniform (τ : StepRate) : Costs.Uniform (pageFee τ) := by
  refine ⟨Tame.const _,Tame.const _,?_,TameOn.fixed (pageFee τ 0).gain⟩
  exact ⟨_,(Tame.var.add Tame.var).add (Tame.const 1),
    fun _ _ _ p q => Nat.add_le_add_right (Nat.add_le_add p q) _⟩

theorem clock_bound [T2Space S] (cap : IsCappedSurface S Shat) (h : OrderedSize time z)
    (a : difficulty Shat ≤ m) (b : χ.Φ.V.ncard ≤ m) (r : j+5 ≤ w.top)
    (τ : StepRate) :
    ∃ W, Scene cap χ W (j+1) 4 true ∧ W.floor = 1 ∧
      ∀ x, (pageFee τ m).initial w.top ≤ z x → time x ≤ z x ∧ z x ≤ W.size (time x) ∧
      W.opening τ + W.factor τ (time x) ≤ growthFee τ (z x) := by
  obtain ⟨u,q,v,t⟩ := h.profile
  let p := fun t => 100*(m+w.top+u t+10)
  have hc : numCuffs S ≤ m := (perimeter χ.isSurface χ.Φ).1.trans b
  let W : Load := ⟨p,numCuffs S+2,difficulty Shat,1,
    fun _ _ i => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left (q i) _) _),
    fun t => by unfold p; have := v t; omega,by unfold p;omega,by unfold p;omega⟩
  refine ⟨W,⟨?_,rfl,rfl,Nat.zero_lt_one⟩,rfl,?_⟩
  · change mass _ _ _ _ ≤ p 0
    unfold mass p
    omega
  intro x l
  change m+w.top+1 ≤ z x at l
  have h₀ := t x
  have h₁ := v (time x)
  have h₂ : W.size (time x) ≤ 100*(2*z x+10) := by
    change p _ ≤ _
    unfold p
    omega
  refine ⟨by omega,?_,Load.both ?_⟩
  · change _ ≤ p _
    unfold p
    omega
  refine τ.room_mono h₂ (W.rim.trans ((W.grow (Nat.zero_le _)).trans h₂))
    (W.base.trans ((W.grow (Nat.zero_le _)).trans h₂)) ?_
  omega

end PaintCost
#print axioms PaintCost.clock_bound
end
end SCG.Hardy
