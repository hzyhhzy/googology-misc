import GM.Interior
import GraphMinor.GM19.Section14af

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

abbrev Code := WheelFrame.CodeT
abbrev Letter (α β : Type) := α ⊕ (Code × β)

def regular (Ω : QuasiOrder β) (b : ℕ) : QuasiOrder (Code × β) where
  E := codeSet (2*b+3) ×ˢ Ω.E
  le x y := y.1 = x.1 ∧ Ω.le x.2 y.2
  refl _ h := ⟨rfl,Ω.refl _ h.2⟩
  trans _ h _ k _ l a c := ⟨c.1.trans a.1,Ω.trans _ h.2 _ k.2 _ l.2 a.2 c.2⟩

theorem regular_wqo (h : Ω.IsWQO) (b : ℕ) : (regular Ω b).IsWQO := by
  intro f e
  obtain ⟨g,c,u,m⟩ := exists_subseq_const (finite_codeSet (2*b+3))
    (fun i => (f i).1) (fun i => (e i).1)
  obtain ⟨i,j,a,l⟩ := h (fun i => (f (g i)).2) (fun i => (e _).2)
  exact ⟨_,_,u a,(m j).trans (m i).symm,l⟩

def longOrder (α : Type) (Ω : QuasiOrder β) (b : ℕ) : QuasiOrder (Letter α β) :=
  (regular Ω b).map Sum.inr Sum.inr_injective

def longSupply (α : Type) (W : SCG.Upper.Family P β) (b : ℕ) :
    SCG.Upper.Family P (Letter α β) where
  on s a := ∃ t ∈ codeSet (2*b+3), ∃ w, W.on s w ∧ a = .inr (t,w)
  grow := by
    rintro _ _ _ v ⟨t,m,w,u,rfl⟩
    exact ⟨_,m,_,W.grow v u,rfl⟩

theorem long_paid (h : Paid b0 W Ω.le) (α : Type) (b : ℕ) :
    Paid b0 (longSupply α W b) (longOrder α Ω b).le := by
  have : Finite (codeSet (2*b+3)) := (finite_codeSet _).to_subtype
  have t := (Paid.finite h.vis (allOf P (codeSet (2*b+3))) Eq (fun _ => rfl)).product h
  refine t.represent (fun x y => x = .inr (y.1.val,y.2)) ?_ ?_
  · rintro s _ ⟨c,m,a,p,rfl⟩
    exact ⟨(⟨c,m⟩,a),⟨trivial,p⟩,rfl⟩
  rintro _ _ x y rfl rfl ⟨e,k⟩
  exact ⟨_,_,rfl,rfl,congrArg Subtype.val e.symm,k⟩

def inner (β : Type) (U : QuasiOrder α) : QuasiOrder (Letter α β) :=
  U.map Sum.inl Sum.inl_injective

def scheme (χ : ColourScheme S α) (hX : IsSurface ↥Fᶜ) (hC : ConnectedSpace ↥Fᶜ)
    (Φ : GM19.Frame ↥Fᶜ) (h : Ω.IsWQO) (b : ℕ) (a₀ : α) : ColourScheme ↥Fᶜ (Letter α β) :=
  cutScheme hX hC Φ (inner β χ.Ω2) (inner β χ.Ω3) (longOrder α Ω b)
    (QuasiOrder.map_isWQO _ χ.isWQO_2) (QuasiOrder.map_isWQO _ χ.isWQO_3)
    (QuasiOrder.map_isWQO _ (regular_wqo h b)) (.inl a₀)

#print axioms long_paid

end Rim
end Paint

end
end SCG.GMT
