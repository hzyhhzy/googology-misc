import GM.RimTags

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Rim
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α β I : Type} {χ : ColourScheme S α} {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {Ω : QuasiOrder β} {A : Set (ColouredPainting χ)}
  {D D' : TangleDatum cap χ} {F : Set S} {Z : Set ↥Fᶜ} {Φ : GM19.Frame ↥Fᶜ}
  {ε : Set ↥Fᶜ → Bool} {p : GM19.Slice F D} {r : GM19.Slice F D'}
  {b n : ℕ} {W : SCG.Upper.Family P β} {a₀ : α} {s : P.Pt}
  {T : Palette P χ} {d : O}

variable {q : α ⊕ α} {ξ : Arrows D β} {η : Arrows D' β}
  {hX : IsSurface ↥Fᶜ} {hC : ConnectedSpace ↥Fᶜ} {h : Ω.IsWQO}

variable {N V : Set ↥Fᶜ} {t : ↥Fᶜ → Option ZData}
  {x y : Chart cap χ Ω F b} {ω : Ω.IsWQO}
variable {d' : O}
-- Adapted from GraphMinor/GM19/Section14ae.lean (Family.exists_pair).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem aligned_bound [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (v : Meter (T.cut q) (insideRel χ) d) (k : BeforeCost d')
    (u : d < Λ) (e : cost cap d < d') (w : (internal (cost cap d)).start ≤ b0.start)
    (z : ArmOrder b0 Ω W) (f : V.Finite) :
    Paid b0 ((charts cap Ω T q A W b V).subset (aligned N Z ε t)) (cmp hd) := by
  by_cases h₀ : ∃ s x, (charts cap Ω T q A W b V).on s x ∧ aligned N Z ε t x
  case neg => exact Paid.vacuous z.cost.vis _ (fun s x a => h₀ ⟨s,x,a⟩)
  obtain ⟨_,x,m,a⟩ := h₀
  have : Nonempty ↥Fᶜ := x.p.connected.toNonempty
  have : Finite ↥Z := (f.subset (a.2.1 ▸ m.2.2.2.2)).to_subtype
  obtain ⟨Φ,H⟩ := make_frame a
  let a₀ := label q
  let χ' := scheme χ x.p.isSurface x.p.connected Φ z.global b a₀
  let g : ∀ x : Chart cap χ Ω F b, aligned N Z ε t x → ColouredPainting χ' :=
    fun y r => piece y.p y.ξ (H y r) z.global a₀ y.bound y.valid'
  let B : Set (ColouredPainting χ') :=
    {o | ∃ (y : Chart cap χ Ω F b) (r : aligned N Z ε t y), y.D.P ∈ A ∧ o = g y r}
  have ok : Together B := by
    rcases cl.similarly_oriented with h|⟨o,ho⟩
    · exact Or.inl fun a => h (x.p.orientable a)
    obtain ⟨o',ho'⟩ := GM19.fragmentOrientation S _ x.p.K Subtype.val χ.isSurface χ.connected
      x.p.fd.pull.frag o
    refine Or.inr ⟨o',?_⟩
    rintro _ ⟨y,r,i,rfl⟩ t ht p c d e a
    exact y.p.paint_pos ε ho' (fun _ l n =>
      ho _ (cl.image_mem _ i _ _ y.p.hf.symm y.p.isImage) _ l n) t ht p c d e a
  obtain ⟨c⟩ := x.p.nonempty_capped
  have corePay := paid (hX := x.p.isSurface) (hC := x.p.connected) (Φ := Φ)
    (a₀ := a₀) (b := b) v k c u e w z ok
  have tagPay : Paid b0 (SCG.Upper.Family.pi (fun _ : ↥Z => W.pair W))
      (each (fun _ => both Ω.le Ω.le)) :=
    Paid.pi z.cost.vis (fun _ => z.cost.product z.cost)
  refine (corePay.product tagPay).represent
    (fun x y => ∃ a : aligned N Z ε t x, y = (g x a,accessory a)) ?_ ?_
  · rintro s y ⟨⟨⟨m,v⟩,c,r,_⟩,a⟩
    exact ⟨(g y a,accessory a),⟨⟨⟨y,a,m,rfl⟩,allowed (hp := H y a) (vp := y.valid') (cp := y.bound)
      v r.on l c⟩,accessory_on a r⟩,a,rfl⟩
  rintro x y _ _ ⟨a,rfl⟩ ⟨c,rfl⟩ ⟨o,s⟩
  exact back (hp := H x a) (hr := H y c) (cp := x.bound) (cr := y.bound)
    (vp := x.valid') (vr := y.valid') (h := z.global) (a₀ := a₀)
    a.2.2.1 c.2.2.1 (special a c s) o hd

#print axioms aligned_bound

end Rim
end Paint

end
end SCG.GMT
