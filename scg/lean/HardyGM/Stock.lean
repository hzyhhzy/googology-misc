import HardyGM.Roles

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
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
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

namespace Wallet

def tag (χ : ColourScheme S α) (z : α) : Role χ :=
  if h : ∃ i, z ∈ domain χ i then h.choose else .inl false

omit [T2Space S] [T2Space Shat] in
theorem tag_of (hd : χ.IsDisjoint) {z : α} {i : Role χ} (v : z ∈ domain χ i) : tag χ z = i := by
  have p : ∃ i, z ∈ domain χ i := ⟨i,v⟩
  rw [tag,dite_eq_left p]
  exact role_same hd p.choose_spec v

def stock (D : Wallet P χ) : Family P (Stamped α) where
  on s z := (D.branch (tag χ z.2)).on s z
  grow h e := (D.branch _).grow h e

def price (D : Wallet P χ) (z : Stamped α) := D.cost (tag χ z.2) z+5

omit [T2Space S] [T2Space Shat] in
theorem stock_of (hd : χ.IsDisjoint) {t L : ℕ} (u : (D₀.labels t L).Allows s x)
    {e : Set S} (v : e ∈ x.Γ.E) :
    D₀.stock.on s (t,x.φ e) ∧ D₀.price (t,x.φ e) ≤ L+5 := by
  suffices ∃ i : Role χ, (D₀.branch i).on s (t,x.φ e) ∧ D₀.cost i (t,x.φ e) ≤ L by
    obtain ⟨i,h,k⟩ := this
    change (D₀.branch (tag χ (x.φ e))).on s _ ∧ D₀.cost (tag χ (x.φ e)) _+5 ≤ L+5
    rw [tag_of hd (i := i) h.2]
    exact ⟨h,Nat.add_le_add_right k 5⟩
  rcases x.cases v with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,T,r,i,g⟩
  · have z := u.two e v a b
    exact ⟨.inl false,⟨z.1,c⟩,z.2⟩
  · have z := u.three e v a b
    exact ⟨.inl true,⟨z.1,c⟩,z.2⟩
  refine ⟨.inr ⟨T,r⟩,?_⟩
  simp only [branch,source,cost]
  by_cases p : χ.Φ.isLong T
  · rw [dite_eq_left p,dite_eq_left p]
    have z := u.long e v ⟨T,r,p⟩ ⟨a,i⟩
    exact ⟨⟨z.1,g⟩,z.2⟩
  rw [dite_eq_right p,dite_eq_right p]
  exact ⟨⟨trivial,g⟩,Nat.zero_le _⟩

omit [T2Space Shat] in
theorem stock_paid (w : Funding D₀ M d) :
    Priced D₀.stock (Stamped.rel χ.unionLE) (fee Λ j) M
      (d+j+χ.Φ.V.ncard+15) D₀.price := by
  have : Finite χ.Φ.sides := χ.Φ.finite_sides.to_subtype
  let _ : Fintype (Role χ) := Fintype.ofFinite _
  have a := Priced.indexed (C := fun _ : Role χ => Stamped α)
    (T := fun _ => Stamped.rel χ.unionLE) (U := D₀.branch) (F := D₀.cost) le_rfl
    (shown_base P M) (branch_price w)
  have l : Fintype.card (Role χ) = 2 + χ.Φ.V.ncard := by
    rw [← Nat.card_eq_fintype_card]
    unfold Role
    rw [Nat.card_sum,Nat.card_coe_set_eq,(perimeter χ.isSurface χ.Φ).2.1,
      Nat.card_eq_fintype_card,Fintype.card_bool]
  refine (a.enlarge le_rfl (by omega : _ ≤ d+j+χ.Φ.V.ncard+15)).represent (fun z p => p.2 = z)
    (fun s z h => ⟨⟨tag χ z.2,z⟩,h,rfl,le_rfl⟩) ?_
  rintro _ _ x y rfl rfl e
  cases e
  assumption

omit [T2Space Shat] in
theorem branch_supply (hd : χ.IsDisjoint) (w : Funding D₀ M d)
    (h : fee Λ j ≤ u₀.rank) (g : d+j+χ.Φ.V.ncard+15 ≤ u₀.reserve)
    (p : ∀ t, 6 ≤ u (W.space τ ℓ t)) :
    Supply (visit (D₀.rosterFor A₀ W) W τ u ℓ) M u₀ := by
  refine ⟨_,_,(stock_paid w).enlarge h g,?_⟩
  rintro t z L s x ⟨a,b,k,⟨_,d,_⟩,_⟩ e v
  obtain ⟨r,i⟩ := stock_of hd d v
  exact ⟨r,i.trans ((show a+5 ≤ 6*a by omega).trans ((Nat.mul_le_mul_right _ (p _)).trans k))⟩

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.branch_supply

end
end SCG.Hardy
