import HardyGM.RowRepair
import HardyGM.Fallback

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

def wheelFee (ν b : ℕ) :=
  joinFee (rowFee (6*cutters ν) b) (tower featureHeight (ν+6*cutters ν))

theorem wheel_uniform {U V : ℕ → ℕ} (p : Tame U) (q : Tame V) :
    Costs.Uniform (fun n => wheelFee (U n) (V n)) := by
  let k := (Tame.const 6).mul (cutters_tame.comp p)
  exact join_uniform (row_uniform k q) ((tower_tame featureHeight).comp (p.add k))

theorem wheel_ceiling : ∃ F : ℕ → Fare, Costs.Uniform F ∧
    ∀ {ν b}, b ≤ ν → FitsFee (wheelFee ν b) (F ν) := by
  obtain ⟨u,h⟩ := ceiling_four (fun ν b _ _ => wheelFee ν b)
    (fun a b _ _ => wheel_uniform a b)
  exact ⟨_,ceiling_uniform u,fun l => h le_rfl l le_rfl le_rfl⟩

omit [T2Space S] in
theorem picked_info {e : Set S} (a : e ∈ x.Γ.E) (k : GM19.Painting.IsInternal e) :
    Rim.label (picked x e) = x.φ e ∧
      (((tilde e).ncard = 2 ∧ Rim.label (picked x e) ∈ χ.Ω2.E) ∨
       ((tilde e).ncard = 3 ∧ Rim.label (picked x e) ∈ χ.Ω3.E)) := by
  rcases x.Γ.edge_shape e a with ⟨v,_⟩|⟨v,_⟩
  · rw [picked,ite_eq_left v]
    exact ⟨rfl,Or.inl ⟨v,x.internal_2_mem e a k v⟩⟩
  rw [picked,ite_eq_right (by omega)]
  exact ⟨rfl,Or.inr ⟨v,x.internal_3_mem e a k v⟩⟩

theorem wheel_fallback (step : StepLaw u τ) (proj : ProjectionLaw u τ)
    (fits : ∀ {ν b}, b ≤ ν → FitsFee (wheelFee ν b) (F' ν)) :
    Fallback j τ u F' := by
  intro P S Shat α _ _ _ _ _ cap χ rot D A M L W d a t hd cl v h _ p s x hx _ Q f N _ _ _ G C v' b l _ cut
  let ν := radius (W.size x.time)
  let k := 6*cutters ν
  let d₀ := D.pull (forgetState s)
  let c₀ := callAt d₀ A W τ u x.time f
  have v₀ := W.grow (Nat.zero_le x.time)
  have v₁ : W.size 0 ≤ ν := v₀.trans (radius_ge _)
  have v₂ : ν ≤ k := by
    have := cutters_cap ν
    unfold k
    omega
  have g : difficulty Shat ≤ W.size x.time := by
    have a := v.ready
    unfold mass at a
    omega
  have v₃ := v.vertices.trans v₁
  obtain ⟨a₀,b₀,c,ha,hb,hc,⟨e⟩⟩ := v.model
  have large : W.size 0 ≤ ν + k := v₁.trans (Nat.le_add_right ..)
  obtain ⟨cat⟩ := catalogue (χ := χ) (n := k) e (ha.trans large) (hb.trans large)
    (hc.trans large) (v.vertices.trans large) (Nat.le_add_left ..)
  obtain ⟨_,_,_,_,w⟩ := Wallet.allowed hx
  have w' : x.val.Γ.E.ncard ≤ ν := w.trans (radius_ge _)
  have cnt : numCuffs S ≤ ν := (perimeter χ.isSurface χ.Φ).1.trans v₃
  intro n hn h₀ y hy yi ne
  obtain ⟨r,_,lr,c⟩ := cut y hy yi ne
  obtain ⟨eq,hk⟩ := picked_info hy yi
  have z : RimRate cap (d₀.pull f) A W τ u x.time (picked x.val y) N
      (phase cap χ L a t) r (reserveAt W u τ x.time j b) k :=
    ⟨p,step,proj,reserve_gap (h.main.small.trans (below_limit _)) l,
      (internal_mono lr).trans le_self_add,Rim.legal_mark (picked_mem hy yi),cl,c,
      v.positive,x.clock,g,le_rfl,v₃.trans v₂⟩
  have capB : 2*n*5^(2*x.val.Γ.E.ncard) ≤ ν := wheel_radius h₀ rfl
  rw [← eq]
  exact (z.repair (C := c₀) hd hk cat (by omega : 4 ≤ n)
    (rowSize_le capB w' cnt) (fun _ _ h => h) (fun _ _ _ _ _ a => Received.lift a)).more
      (fits capB)

theorem recovered : ∃ F : ℕ → Fare, Costs.Uniform F ∧ Recovery F (Amplifier.const 1 (by decide)) := by
  obtain ⟨F,r,t⟩ := wheel_ceiling
  exact ⟨F,r,fun _ _ a b _ _ => wheel_fallback a b t⟩

theorem surface_complete : ∃ τ : StepRate, ∀ j γ, Prior j τ γ := by
  obtain ⟨_,f,h⟩ := recovered
  exact surface_rate f h

end PaintCost
#print axioms PaintCost.surface_complete
end
end SCG.Hardy
