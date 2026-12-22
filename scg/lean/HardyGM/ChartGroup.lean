import HardyGM.WheelContext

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

variable {X₀ : I → Rim.Chart cap χ π F₀ B₀}

theorem WheelContext.group [Infinite α]
    (h : WheelContext cap D₀ A₀ W τ u ℓ token M γ a w c i Y' rate π B₀ n)
    (hd : χ.IsDisjoint) (f : V₀.Finite) (size : V₀.ncard ≤ n)
    (read : ∀ s x, D.on s x →
      ReadChart D₀ A₀ W τ u ℓ token Y' rate V₀ s (X₀ x) (time x) (z x) (L x))
    (r : ∀ x, Rim.aligned N₀ Z₀ ε tag₀ (X₀ x)) :
    Posted w c D (Records (fun x y => Rim.cmp hd (X₀ x) (X₀ y)) time) M (i+6+n)
      (fun x => compareFee (z x) (L x+12)+8*n) := by
  by_cases u₁ : ∃ s x, D.on s x
  case neg => exact Posted.empty (fun s x e => u₁ ⟨s,x,e⟩)
  obtain ⟨s,x,e⟩ := u₁
  let y := X₀ x
  let _ : Nonempty ↥F₀ᶜ := y.p.connected.toNonempty
  have : Finite ↥Z₀ := (f.subset ((r x).2.1 ▸ (read s x e).2.2.2.2)).to_subtype
  obtain ⟨Φ,H⟩ := Rim.make_frame (r x)
  let badge := Rim.label token
  let χ' := Rim.scheme χ y.p.isSurface y.p.connected Φ h.global B₀ badge
  let wheel := D₀.wheel ℓ token Y' rate y.p.isSurface y.p.connected Φ h.global B₀ badge
  let out : I → ColouredPainting χ' :=
    fun j => Rim.piece (X₀ j).p (X₀ j).ξ (H _ (r j)) h.global badge (X₀ j).bound (X₀ j).valid'
  let A' := {p | ∃ j, (X₀ j).D.P ∈ A₀ ∧ p = out j}
  have a' : Together A' := by
    rcases h.count.similarly_oriented with o|⟨o,g⟩
    · exact Or.inl fun t => o (y.p.orientable t)
    obtain ⟨o',g'⟩ := GM19.fragmentOrientation S _ y.p.K Subtype.val χ.isSurface χ.connected
      y.p.fd.pull.frag o
    refine Or.inr ⟨o',?_⟩
    rintro _ ⟨j,m,rfl⟩ u v p a b c e
    exact (X₀ j).p.paint_pos ε g' (fun _ l n =>
      g _ (h.count.image_mem _ m _ _ (X₀ j).p.hf.symm (X₀ j).p.isImage) _ l n) u v p a b c e
  obtain ⟨cap'⟩ := y.p.nonempty_capped
  have le := h.width
  have d : Listed wheel M w c (i+2) a :=
    Wallet.wheel_listed h.start (by omega) h.spent h.arm h.tariff
  have b : DueEarlier cap' a γ w (i+2) :=
    ⟨h.prior.gap,h.prior.rank.trans (w.monotone (by omega))⟩
  have q : FitChild cap' χ' W τ ℓ := by
    apply wheel_fit h.proj h.genus
    change Φ.V.ncard ≤ _
    rw [(H _ (r x)).V_eq]
    exact (h.compare (read s x e) f size).2.2.1.trans h.bound
  have paid : Posted w c D (Records (fun x y => linear (out x) (out y)) time) M (i+6)
      (fun x => compareFee (z x) (L x+12)) := by
    refine d.paid (H := out) (L := fun j => L j+12) (z := z) (time := time) b h.earlier
      h.step h.width h.start a' q h.base h.pos ?_
    intro s j k
    obtain ⟨rc,cv,ar,_,_⟩ := read s j k
    refine ⟨rc.since,rc.large,⟨j,rc.member,rfl⟩,?_,?_⟩
    · exact Wallet.wheel_allows rc.since (Rim.allowed (hp := H _ (r j)) (vp := (X₀ j).valid')
        (cp := (X₀ j).bound) rc.labels ar.on h.mark cv)
    have e' := (h.compare (read s j k) f size).2.1
    have l := piece_size (hπ := h.global) (badge := badge) _ rc.size (H _ (r j))
      (X₀ j).bound (X₀ j).valid'
    exact ⟨l.1.trans e',l.2.trans e'⟩
  refine supplement h.start (by omega) h.arm paid (by omega)
    (fun j => Rim.accessory (r j)) ?_ ?_ ?_
  · intro s j m t
    have a := Rim.accessory_on (r j) (read s j m).2.2.1 t
    exact ⟨a.1.1,a.2.1,accessory_fee (h.compare (read s j m) f size).1 a.1.2 a.2.2⟩
  · rw [Nat.card_coe_set_eq,← (r x).2.1]
    exact (h.compare (read s x e) f size).2.2.2
  intro x y w v
  exact Rim.back (hp := H _ (r x)) (hr := H _ (r y)) (cp := (X₀ x).bound) (cr := (X₀ y).bound)
    (vp := (X₀ x).valid') (vr := (X₀ y).valid') (h := h.global) (a₀ := badge)
    (r x).2.2.1 (r y).2.2.1 (Rim.special (r x) (r y) v) w hd

end PaintCost
#print axioms PaintCost.WheelContext.group

end
end SCG.Hardy
