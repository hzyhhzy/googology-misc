import HardyGM.WheelMove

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

open Pins Wallet
variable {v : List (α ⊕ α)} {fixed : Bool} {R : ℕ}
  {X₀ : I → Rim.Chart cap χ π F₀ B₀}

structure PinChart (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (D : Wallet P χ) (A : Set (ColouredPainting χ)) (fixed : Bool)
    (v : List (α ⊕ α)) (q : α ⊕ α) (R : ℕ) (M : P.Pt → ℕ) (w : Lane)
    (c i : ℕ) (Y : Family P (Stamped β)) (rate : Stamped β → ℕ) (π : QuasiOrder β)
    (b n ν : ℕ) (F : Fare) : Prop where
  earlier : PageSpec fixed R v.length ν (fun _ _ => True) F
  ready : Ready F P M w c
  frame : 2 ≤ j
  mark : Rim.legal χ q
  count : IsPaintingClass χ A
  guard : Paint.Protected A
  few : Scarce A R (q :: v)
  stamp : Stamp fixed rot D (q :: v) M (snapshot w c i)
  global : π.IsWQO
  arm : Posted w c Y (Stamped.rel π.le) M i rate
  tariff : wheelCodes (2*b+3) ≤ c
  genus : difficulty Shat ≤ ν
  bound : n ≤ ν

def ReadPage (D : Wallet P χ) (A : Set (ColouredPainting χ)) (q : α ⊕ α)
    (Y : Family P (Stamped β)) (rate : Stamped β → ℕ) (V : Set ↥F₀ᶜ)
    (m : ℕ) (s : P.Pt) (x : Rim.Chart cap χ π F₀ B₀) (t z L : ℕ) :=
  (((D.page A).part t z L).on s x.D.P ∧ m ≤ z) ∧ Rim.Covered x.p q ∧
    Rim.Ready (Wallet.permit Y rate t L) s x ∧ x.p.markN ⊆ V ∧ x.p.markZ ⊆ V

theorem ReadPage.grow (e : P.ext s s') {x : Rim.Chart cap χ π F₀ B₀} {t z L : ℕ}
    (r : ReadPage D₀ A₀ token Y' rate V₀ m s x t z L) :
    ReadPage D₀ A₀ token Y' rate V₀ m s' x t z L := by
  obtain ⟨⟨p,h⟩,a,g,b⟩ := r
  exact ⟨⟨((D₀.page A₀).part _ _ _).grow e p,h⟩,a,fun A h => (permit Y' rate t L).grow e (g A h),b⟩
-- Adapted from GraphMinor/GM19/Section14ae.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
theorem PinChart.group [Infinite α]
    (h : PinChart cap rot D₀ A₀ fixed v token R M w c i Y' rate π B₀ n ν F)
    (hd : χ.IsDisjoint) (f : V₀.Finite) (size : V₀.ncard ≤ n)
    (o : OrderedSize time z)
    (read : ∀ s x, D.on s x →
      ReadPage D₀ A₀ token Y' rate V₀ (F.initial w.top) s (X₀ x) (time x) (z x) (L x))
    (r : ∀ x, Rim.aligned N₀ Z₀ ε tag₀ (X₀ x)) :
    Posted w c D (Records (fun x y => Pivot.Guests.compareChart rot hd (X₀ x) (X₀ y)) time)
      M (i+2+F.steps+n) (fun x => F.gain (3*z x)*(L x+12)+8*n) := by
  by_cases u₁ : ∃ s x, D.on s x
  case neg => exact Posted.empty (fun s x e => u₁ ⟨s,x,e⟩)
  obtain ⟨s,x,e⟩ := u₁
  let y := X₀ x
  let _ : Nonempty ↥F₀ᶜ := y.p.connected.toNonempty
  have : Finite ↥Z₀ := (f.subset ((r x).2.1 ▸ (read s x e).2.2.2.2)).to_subtype
  obtain ⟨Φ,H⟩ := Rim.make_frame (r x)
  let badge := Rim.label token
  let χ' := Rim.scheme χ y.p.isSurface y.p.connected Φ h.global B₀ badge
  let wheel := D₀.wheel 0 token Y' rate y.p.isSurface y.p.connected Φ h.global B₀ badge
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

  have safe : Paint.Protected A' := by
    rintro _ ⟨j,a,rfl⟩
    have z := h.guard _ (h.count.image_mem _ a _ _ (X₀ j).p.hf.symm (X₀ j).p.isImage)
    exact z.fragment (X₀ j).p.fd _
  have few : Scarce A' R (v.map Rim.inject) := by
    rintro _ ⟨j,a,rfl⟩ u e
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp e
    exact (h.few _ (h.count.image_mem _ a _ _ (X₀ j).p.hf.symm (X₀ j).p.isImage) _
      (List.mem_cons_of_mem _ k)).piece
  have l : j ≤ w.top := (Nat.le_add_right ..).trans h.ready.room
  let ρ := Pivot.Gate.extend (χ := χ) β rot
  have stamp : Stamp (χ := χ') fixed ρ wheel (v.map Rim.inject) M (snapshot w c (i+2)) :=
    h.stamp.wheel h.ready.seen l h.arm h.tariff (fun t => Critical.orient t y.p.fd)
  have verts : χ'.Φ.V.ncard ≤ ν := by
    change Φ.V.ncard ≤ _
    rw [(H _ (r x)).V_eq]
    exact (ncard_le_ncard (read s x e).2.2.2.1 f).trans (size.trans h.bound)
  have a₀ : Check (wheel.page A') (Pivot.flex (χ := χ') ρ) M (snapshot w c (i+2)) F :=
    h.earlier cap' h.frame (List.length_map ..) h.genus verts trivial stamp (fun _ => a') safe few
  have paid : Posted w c D (Records (fun x y => Pivot.flex (χ := χ') ρ (out x) (out y)) time)
      M (i+2+F.steps) (fun x => F.gain (3*z x)*(L x+12)) := by
    refine a₀ (Base.same P) out D (L := fun x => L x+12) (z := fun x => 3*z x)
      h.ready (Active.now ..) (fun _ => le_rfl) ⟨?_,fun _ => by omega,?_,
        o.post (g := fun n => 3*n) (fun _ _ v => Nat.mul_le_mul_left _ v) (fun _ => by omega)⟩
    · intro s j k
      obtain ⟨⟨⟨m,b,d⟩,_⟩,cv,ar,_,_⟩ := read s j k
      refine ⟨⟨j,m,rfl⟩,?_,piece_size _ d (H _ (r j)) (X₀ j).bound (X₀ j).valid'⟩
      exact Wallet.wheel_allows (o.positive j) (Rim.allowed (hp := H _ (r j))
        (vp := (X₀ j).valid') (cp := (X₀ j).bound) b ar.on h.mark cv)
    exact fun s j m => (read s j m).1.2.trans (by omega)
  refine supplement h.ready.seen l h.arm paid (by omega)
    (fun j => Rim.accessory (r j)) ?_ ?_ ?_
  · intro s j m t
    have a := Rim.accessory_on (r j) (read s j m).2.2.1 t
    exact ⟨a.1.1,a.2.1,(show max _ _+8 ≤ L j+12 by
      have := a.1.2
      have := a.2.2
      omega).trans (Nat.le_mul_of_pos_left _ (F.gain.pos _))⟩
  · rw [Nat.card_coe_set_eq,← (r x).2.1]
    exact (ncard_le_ncard (read s x e).2.2.2.2 f).trans size
  intro x y w v
  exact Pivot.Gate.back (hp := H _ (r x)) (hr := H _ (r y)) (cp := (X₀ x).bound)
    (cr := (X₀ y).bound) (vp := (X₀ x).valid') (vr := (X₀ y).valid')
    (h := h.global) (a₀ := badge) (r x).2.2.1 (r y).2.2.1 (Rim.special (r x) (r y) v) w hd

end PaintCost
#print axioms PaintCost.PinChart.group
end
end SCG.Hardy
