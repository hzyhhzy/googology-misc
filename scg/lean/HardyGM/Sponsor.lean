import HardyGM.RowRecovery
import GM.GuestProof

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

/-- Prices for all letters. The credit may vary with later invocations. -/
structure Sponsor (D : Wallet P χ) (M : P.Pt → ℕ) (u₀ : Credit) : Prop where
  high : apex ≤ u₀.rank
  main : Priced D.main (Stamped.rel (insideRel χ)) u₀.rank M u₀.reserve D.value
  rim : ∀ r, Priced (D.rim r) (Stamped.rel (χ.ΩS r.val).le) u₀.rank M u₀.reserve (D.rate r)

theorem Sponsor.pull (b : Sponsor D₀ M u₀) (f : Base P Q)
    (l : ∀ s, M (f.atP s) ≤ N s) : Sponsor (D₀.pull f) N u₀ :=
  ⟨b.high,b.main.pull f l,fun r => (b.rim r).pull f l⟩

theorem Sponsor.next (b : Sponsor D₀ M u₀) (r : u₀.rank ≤ v₀.rank) (s : u₀.reserve ≤ v₀.reserve) :
    Sponsor D₀ M v₀ :=
  ⟨b.high.trans r,b.main.enlarge r s,fun i => (b.rim i).enlarge r s⟩

theorem Sponsor.active (b : Sponsor D₀ M u₀) (a : Active u₀ w c i) :
    Sponsor D₀ M (snapshot w c i) :=
  b.next a.low a.budget

/-- Apply the same fixed cost to every incoming letter. -/
def Wallet.incur (D : Wallet P χ) (f : Base P Q) (d : ℕ) : Wallet Q χ :=
  {D.debit f d with value := fun x => d + D.value x}

theorem Wallet.incur_allows {t L : ℕ} {s : Q.Pt}
    (h : (D₀.labels t L).Allows (f₀.atP s) x) (d : ℕ) :
    ((D₀.incur f₀ d).labels t (d+L)).Allows s x := by
  refine ⟨?_,?_,(Wallet.debit_allows h d).long⟩
  · intro e m k g
    have a := h.two e m k g
    exact ⟨a.1,Nat.add_le_add_left a.2 _⟩
  intro e m k g
  have a := h.three e m k g
  exact ⟨a.1,Nat.add_le_add_left a.2 _⟩

def Live (rot : Pivot χ.Ω3) (D : Wallet P χ) :=
  ∀ t L, rot.Room (D.labels t L) ∧ rot.Mobile (D.labels t L)

theorem Live.incur (a : Live rot D₀) (f : Base P Q) (d : ℕ) :
    Live rot (D₀.incur f d) := by
  intro t L
  constructor
  · intro s x h z
    have b : d + D₀.value (t,.inr x) ≤ L := h.2
    obtain ⟨p,k,y⟩ := (a t (L-d)).1 (f.atP s) x ⟨h.1,by omega⟩ z
    exact ⟨p,k,y.1,show d + D₀.value (t,.inr (rot.act p x)) ≤ L from by
      have : D₀.value (t,.inr (rot.act p x)) ≤ L-d := y.2
      omega⟩
  intro s x h
  have b : d + D₀.value (t,.inr x) ≤ L := h.2
  exact (a t L).2 (f.atP s) x ⟨h.1,by omega⟩

theorem Wallet.Turns.incur (a : D₀.Turns M d) (f : Base P Q) (q : ℕ)
    (l : ∀ t, M (f.atP t) ≤ N t) : (D₀.incur f q).Turns N d := by
  have k := a.pull f l
  exact ⟨k.same,k.three.relax le_rfl (fun _ => le_rfl) (fun _ => Nat.le_add_left ..)⟩

theorem Sponsor.balances (b : Sponsor D₀ M u₀)
    (g : Cargo f₀ M N γ) (p : u₀.rank ≤ γ) :
    ∃ L', Balances (D₀.incur f₀ u₀.reserve) N d (κo k) L' := by
  let _ := χ.Φ.finite_longSides.fintype
  let V := Slots.start (I := χ.Φ.longSides) Q (fun _ => κo k)
    (fun _ => ⟨level_lt (Nat.lt_succ_self _),fun _ => Hull.cardinal (Ω_pos _) _⟩)
  exact ⟨V,(Cargo.use f₀ g b.main p).cap.relax (Nat.zero_le d)
    (fun _ => le_rfl) (fun _ => le_rfl),
    fun r => (Cargo.use f₀ g (b.rim r) p).cap.relax (Nat.zero_le d)
      (fun _ => le_rfl) (fun _ => le_rfl)⟩

end PaintCost
#print axioms PaintCost.Sponsor.balances
end
end SCG.Hardy
