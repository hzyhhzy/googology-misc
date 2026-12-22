import GM.RimAllowed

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

/-- A comparison involves just two cuts. The two lists of sector labels
therefore fit back into the original infinite colour type. -/
theorem local_encoding [Infinite α] (p : GM19.Slice F D) (r : GM19.Slice F D')
    (ξ : Arrows D β) (η : Arrows D' β) (a₀ : α) :
    ∃ (read : α → Letter α β) (start : α) (c : ↥p.𝒲 → ℕ → α) (e : ↥r.𝒲 → ℕ → α),
      read start = .inl a₀ ∧ (∀ Y i, read (c Y i) = sector p ξ Y i) ∧
        ∀ Y i, read (e Y i) = sector r η Y i := by
  let J := Option ((↥p.𝒲 × ℕ) ⊕ (↥r.𝒲 × ℕ))
  have : Finite ↥p.𝒲 := p.finite_𝒲
  have : Finite ↥r.𝒲 := r.finite_𝒲
  have : Countable J := inferInstance
  obtain ⟨f,hf⟩ := exists_injective_nat J
  let enc := fun i : J => Infinite.natEmbedding α (f i)
  have e : Function.Injective enc := (Infinite.natEmbedding α).injective.comp hf
  let val : J → Letter α β
    | none => .inl a₀
    | some (.inl (Y,i)) => sector p ξ Y i
    | some (.inr (Y,i)) => sector r η Y i
  let read := val ∘ Function.invFun enc
  have k : ∀ i, read (enc i) = val i := fun i => congrArg val (Function.leftInverse_invFun e i)
  exact ⟨read,enc none,(fun Y i => enc (some (.inl (Y,i)))),
    (fun Y i => enc (some (.inr (Y,i)))),k none,fun Y i => k (some (.inl (Y,i))),
    fun Y i => k (some (.inr (Y,i)))⟩

theorem decode_border {read : α → Letter α β} {start : α} {c : ↥p.𝒲 → ℕ → α}
    (e₀ : read start = .inl a₀) (m : ∀ Y i, read (c Y i) = sector p ξ Y i)
    {e : Set ↥Fᶜ} (he : Painting.IsBorder e) :
    read (p.cutφ c start Z e) = colour p ξ a₀ Z e := by
  have u := mt isInternal_iff_not_border.mp (not_not.mpr he)
  rw [GM19.Slice.cutφ,colour,ite_eq_right u,ite_eq_right u]
  by_cases v : Disjoint e Z
  · rw [ite_eq_left v,ite_eq_left v,GM19.Slice.borderCol,border]
    split <;> first | exact m _ _ | exact e₀
  rw [ite_eq_right v,ite_eq_right v,e₀]

theorem decode_inner {x y : α} {R : QuasiOrder α}
    (e : (inner β R).le (.inl x) (.inl y)) : R.le x y := by
  obtain ⟨a,b,l,u,k⟩ := e
  obtain rfl := Sum.inl.inj l
  obtain rfl := Sum.inl.inj u
  exact k

theorem decode_long {Y : ↥p.𝒲} {Y' : ↥r.𝒲} {i t : ℕ}
    (e : (longOrder α Ω b).le (sector p ξ Y i) (sector r η Y' t)) :
    (r.fr Y').code t = (p.fr Y).code i ∧ Ω.le (ξ ((p.fr Y).secArm i)) (η ((r.fr Y').secArm t)) := by
  obtain ⟨a,d,l,u,k⟩ := e
  have w := Sum.inr.inj l
  have z := Sum.inr.inj u
  rw [← w,← z] at k
  exact k

#print axioms local_encoding
#print axioms decode_long

end Rim
end Paint

end
end SCG.GMT
