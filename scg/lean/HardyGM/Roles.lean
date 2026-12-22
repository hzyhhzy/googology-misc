import HardyGM.Funding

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

abbrev Role (χ : ColourScheme S α) := Bool ⊕ χ.Φ.sides

def domain (χ : ColourScheme S α) : Role χ → Set α
  | .inl false => χ.Ω2.E
  | .inl true => χ.Ω3.E
  | .inr t => (χ.ΩS t.1).E

omit [T2Space S] [T2Space Shat] in
theorem role_same (hd : χ.IsDisjoint) {z : α} {i k : Role χ}
    (a : z ∈ domain χ i) (b : z ∈ domain χ k) : i = k := by
  rcases i with (_|_)|i <;> rcases k with (_|_)|k
  · rfl
  · exact (disjoint_left.mp hd.disj_2_3 a b).elim
  · exact (disjoint_left.mp (hd.disj_2_S _ k.property) a b).elim
  · exact (disjoint_left.mp hd.disj_2_3 b a).elim
  · rfl
  · exact (disjoint_left.mp (hd.disj_3_S _ k.property) a b).elim
  · exact (disjoint_left.mp (hd.disj_2_S _ i.property) b a).elim
  · exact (disjoint_left.mp (hd.disj_3_S _ i.property) b a).elim
  congr 1
  exact Subtype.ext (by
    by_contra h
    exact disjoint_left.mp (hd.disj_S_S _ i.property _ k.property h) a b)

def source (D : Wallet P χ) : Role χ → Family P (Stamped α)
  | .inl false => {
    on s z := D.main.on s (z.1,.inl z.2)
    grow := fun h u => D.main.grow h u }
  | .inl true => {
    on s z := D.main.on s (z.1,.inr z.2)
    grow := fun h u => D.main.grow h u }
  | .inr t =>
    if h : χ.Φ.isLong t.1 then D.rim ⟨t.1,t.2,h⟩ else allOf P _

def branch (D : Wallet P χ) (i : Role χ) :=
  (D.source i).subset (fun z => z.2 ∈ domain χ i)

def cost (D : Wallet P χ) : Role χ → Stamped α → ℕ
  | .inl false => fun z => D.value (z.1,.inl z.2)
  | .inl true => fun z => D.value (z.1,.inr z.2)
  | .inr t => if h : χ.Φ.isLong t.1 then D.rate ⟨t.1,t.2,h⟩ else fun _ => 0

omit [T2Space S] [T2Space Shat] in
theorem branch_price (w : Funding D₀ M d) (i : Role χ) :
    Priced (D₀.branch i) (Stamped.rel χ.unionLE) Λ M (d+1) (D₀.cost i) := by
  rcases i with (_|_)|t
  · refine (w.main.enlarge le_rfl (Nat.le_succ d)).rename (fun z => (z.1,.inl z.2))
      (fun _ _ u => u.1) (fun _ _ _ => le_rfl) ?_
    intro s x y a b v
    refine Stamped.intro fun g => Or.inl ⟨a.2,b.2,?_⟩
    cases Stamped.value v g
    assumption
  · refine (w.main.enlarge le_rfl (Nat.le_succ d)).rename (fun z => (z.1,.inr z.2))
      (fun _ _ u => u.1) (fun _ _ _ => le_rfl) ?_
    intro s x y a b v
    refine Stamped.intro fun g => Or.inr (Or.inl ⟨a.2,b.2,?_⟩)
    cases Stamped.value v g
    assumption
  by_cases l : χ.Φ.isLong t.1
  · simp only [branch,source,cost,dite_eq_left l]
    refine ((w.rim ⟨t.1,t.2,l⟩).enlarge le_rfl (Nat.le_succ d)).rename id
      (fun _ _ u => u.1) (fun _ _ _ => le_rfl) ?_
    intro s x y a b v
    exact Stamped.intro fun g => Or.inr (Or.inr ⟨_,t.2,a.2,b.2,Stamped.value v g⟩)
  refine (homogeneous ?_ (Nat.succ_pos d)).priced
  intro s x y a b
  have k := χ.short_singleton t.1 ⟨t.2,l⟩
  have e : x.2 ∈ (χ.ΩS t.1).E := a.2
  have f : y.2 ∈ (χ.ΩS t.1).E := b.2
  have r : x.2 = y.2 := by rw [k,mem_singleton_iff] at e f; exact e.trans f.symm
  exact Or.inl (Or.inr (Or.inr ⟨_,t.2,e,f,by rw [r];exact (χ.ΩS _).refl _ f⟩))

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.branch_price

end
end SCG.Hardy
