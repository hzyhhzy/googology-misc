import HardyGM.Passing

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

def Wallet.strip (D : Wallet P χ) : Wallet P χ where
  main := D.main.subset fun z => ∃ i, z.2 = .inl i
  rim := D.rim
  value := D.value
  rate := D.rate

theorem Wallet.strip_meter (w : Balances D₀ M d a L₀) (h : D₀.Turns M d) :
    Balances D₀.strip M (d+1) 1 L₀ := by
  constructor
  · refine homogeneous ?_ (Nat.succ_pos _)
    rintro s ⟨t,x⟩ ⟨u,y⟩ ⟨p,i,e⟩ ⟨q,k,g⟩
    change x = .inl i at e
    change y = .inl k at g
    subst x y
    exact Stamped.intro fun _ => either.left (h.same s s (t,i) (u,k) p q)
  exact fun i => (w.rim i).relax (Nat.le_succ _) (fun _ => le_rfl) (fun _ => le_rfl)

theorem Wallet.strip_allows {t L : ℕ} (h : (D₀.labels t L).Allows s x)
    (n : ¬(trios x).Nonempty) : (D₀.strip.labels t L).Allows s x := by
  refine ⟨?_,fun e i t u => (n ⟨e,i,t,u⟩).elim,h.long⟩
  intro e v i w
  have q := h.two e v i w
  exact ⟨⟨q.1,_,rfl⟩,q.2⟩

theorem strip_due :
    due cap χ L₀ 1 false ≤ phase cap χ L₀ a true := by
  have h := reserve_sharp (one_lt_k 2) (difficulty Shat)
  have l := (ψ_small (j+6) (level cap χ L₀ + 1)).trans (below_limit _)
  exact (add_le_add_right l.le _).trans
    ((gap_to_limit h Ω₃_lt_Λ.le).le.trans le_self_add)

theorem Scene.strip [T2Space S] (w : Scene cap χ W j d true) (v : ProjectionLaw u τ) :
    ∃ W', Scene cap χ W' j (d+1) false ∧ Bridge W W' τ 0 := by
  have g := v.size (W.size 0)
  have h := w.ready
  have l : mass j (d+1) (difficulty Shat) χ.Φ.V.ncard ≤ τ (W.size 0) := by
    unfold scaleAt at g
    unfold mass at h ⊢
    omega
  obtain ⟨W',e,i,s⟩ := make_load χ cap W τ 0 j (d+1) false l w.positive
  refine ⟨W',e,⟨i,s,w.positive,Or.inl rfl,fun _ => Or.inr ?_⟩⟩
  rw [w.genus,e.genus,w.cuffs,e.cuffs]
  exact ⟨rfl,Nat.lt_succ_self _⟩

end PaintCost
#print axioms PaintCost.strip_due
#print axioms PaintCost.Wallet.strip_meter

end
end SCG.Hardy
