import GM.RimColour
import GM.Marks
import GM.Normalize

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

def inject : α ⊕ α → Letter α β ⊕ Letter α β := Sum.map Sum.inl Sum.inl

theorem injective : Function.Injective (inject (α := α) (β := β)) := by
  rintro (a|a) (c|c) d <;> simp [inject] at d <;> rw [d]

def setOfLabels (T : Palette P χ) (q : α ⊕ α) (W : SCG.Upper.Family P β)
    (hX : IsSurface ↥Fᶜ) (hC : ConnectedSpace ↥Fᶜ)
    (Φ : GM19.Frame ↥Fᶜ) (h : Ω.IsWQO) (b : ℕ) (a₀ : α) :
    Palette P (scheme χ hX hC Φ h b a₀) where
  main := (T.cut q).send inject (fun _ => True)
  rim _ := longSupply α W b

def core (v : Meter (T.cut q) (insideRel χ) d) :
    Meter (setOfLabels T q W hX hC Φ h b a₀).main (insideRel (scheme χ hX hC Φ h b a₀)) d :=
  v.send injective _ (by
    rintro _ _ _ _ (r|r)
    · exact either.left ⟨_,_,rfl,rfl,r⟩
    exact either.right ⟨_,_,rfl,rfl,r⟩)

theorem paid {d' : O} (v : Meter (T.cut q) (insideRel χ) d)
    (k : BeforeCost d') (c : IsCappedSurface ↥Fᶜ Shat)
    (u : d < Λ) (e : cost c d < d') (w : (internal (cost c d)).start ≤ b0.start)
    (z : ArmOrder b0 Ω W)
    {B : Set (ColouredPainting (scheme χ hX hC Φ z.global b a₀))} (g : Together B) :
    Paid b0 ((setOfLabels T q W hX hC Φ z.global b a₀).accepted B) linear := by
  refine k.bound (core v) c u e z.cost.vis w ?_ g
  intro t
  change Paid b0 (longSupply α W b)
    (if Φ.isLong t.val then longOrder α Ω b else QuasiOrder.single (.inl a₀)).le
  rw [ite_eq_left (show Φ.isLong t.val from t.property.2)]
  exact long_paid z.cost _ _

def label : (α ⊕ α) → α := Sum.elim id id

def legal (χ : ColourScheme S α) : (α ⊕ α) → Prop
  | .inl a => a ∈ χ.Ω2.E
  | .inr a => a ∈ χ.Ω3.E

omit [T2Space S] in
theorem legal_mark {x : ColouredPainting χ} (m : q ∈ marks x) : legal χ q := by
  rcases m with ⟨e,⟨a,i,n⟩,rfl⟩|⟨e,⟨a,i,n⟩,rfl⟩
  · exact x.internal_2_mem e a i n
  exact x.internal_3_mem e a i n

omit [T2Space S] in
theorem from_mark {r : α ⊕ α} (e : legal χ q) (u : legal χ r) (m : insideRel χ q r) :
    χ.unionLE (label q) (label r) := by
  cases m with
  | left v => exact Or.inl ⟨e,u,v⟩
  | right v => exact Or.inr (Or.inl ⟨e,u,v⟩)

#print axioms paid

end Rim
end Paint

end
end SCG.GMT
