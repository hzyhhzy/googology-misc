import HardyGM.Wallet
import HardyGM.CapSum
import HardyGM.Exits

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

structure Funding (D : Wallet P χ) (M : P.Pt → ℕ) (d : ℕ) : Prop where
  main : Priced D.main (Stamped.rel (insideRel χ)) Λ M d D.value
  rim : ∀ i, Priced (D.rim i) (Stamped.rel (χ.ΩS i.val).le) Λ M d (D.rate i)

structure Balances (D : Wallet P χ) (M : P.Pt → ℕ) (d : ℕ) (a : O)
    (L : Slots P χ.Φ.longSides) : Prop where
  main : Metered D.main (Stamped.rel (insideRel χ)) M d D.value a
  rim : ∀ i, Metered (D.rim i) (Stamped.rel (χ.ΩS i.val).le) M d (D.rate i) (L.cost i)

omit [T2Space S] [T2Space Shat] in
theorem Balances.funds (c : Balances D₀ M d a L₀) : Funding D₀ M d :=
  ⟨c.main.priced,fun i => (c.rim i).priced⟩

omit [T2Space S] [T2Space Shat] in
theorem Funding.pull (c : Funding D₀ M d) (f : Base P Q) (u : ∀ t, M (f.atP t) ≤ N t) :
    Funding (D₀.pull f) N d :=
  ⟨c.main.pull f u,fun i => (c.rim i).pull f u⟩

omit [T2Space S] [T2Space Shat] in
theorem Balances.pull {Q : Upper.Frame j} (c : Balances D₀ M d a L₀)
    (f : Base P Q) {N : Q.Pt → ℕ} (u : ∀ t, M (f.atP t) ≤ N t) :
    Balances (D₀.pull f) N d a (L₀.pull f) :=
  ⟨c.main.pull f u,fun i => (c.rim i).pull f u⟩

theorem shown_base (P : Upper.Frame j) (M : P.Pt → ℕ) : Shown P M Λ 1 := by
  have z : Shown P M 0 0 := ⟨fun _ => Hull.zero,fun _ => Short.zero _⟩
  have v := z.internal (Ω_pos _)
  have e : (Upper.internal 0).start = Λ := by
    change Buchholz.psi ⊤ 0 = Λ
    rw [psi_top zero_le,Buchholz.tower,add_zero,opow_Λ]
  rw [e] at v
  exact v

theorem homogeneous {D : Family P A} (h : ∀ s x y, D.on s x → D.on s y → R x y) (p : 0 < d) :
    Metered D R M d f 1 := by
  refine ⟨?_,fun s => Sized.mk ?_ ?_ ?_⟩
  · simpa using num_below j 1
  · exact Hull.one (Ω_pos _)
  · have a := Short.number 1
    rw [Nat.cast_one] at a
    exact a.more (by omega)
  intro t x i v _
  refine ⟨0,zero_lt_one,Sized.mk Hull.zero (Short.zero _) ?_⟩
  intro u y g w r
  exact (r x (List.mem_singleton_self _) (h _ _ _ (D.grow g v) w)).elim

end PaintCost
#print axioms PaintCost.shown_base
#print axioms PaintCost.homogeneous

end
end SCG.Hardy
