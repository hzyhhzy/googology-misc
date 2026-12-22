import GM.Trio

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

variable [T2Space S] [T2Space Shat]


def Selected (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ) :=
  ∀ n, 8 ≤ n → Even n → ∀ ω, (∀ t ∈ χ.Φ.longSides, IsBorderLabels x t (ω t)) →
    Four b0 cap hd F x n (5 ^ (2*x.Γ.E.ncard+2)*n) ω ∧
    ∀ e ∈ trios x, Repair b0 hd F (4*n*5^(2*x.Γ.E.ncard)+3)
      (internalFlaw (cap := cap) x.Γ.E.ncard n 3 (x.φ e))

omit [T2Space S] in
theorem Selected.sub {G : Family P (ColouredPainting χ)}
    (h : Selected b0 cap hd F x) (e : ∀ s y, G.on s y → F.on s y) :
    Selected b0 cap hd G x := by
  intro n v u ω w
  obtain ⟨k,q⟩ := h n v u ω w
  exact ⟨⟨k.rep.restrict e (fun _ g => g),fun a => (k.dist a).restrict e (fun _ g => g),
    fun a => (k.free a).restrict e (fun _ g => g),
    fun t i => (k.side t i).restrict e (fun _ g => g)⟩,
    fun t i => (q t i).restrict e (fun _ g => g)⟩

theorem trio_residual (hd : χ.IsDisjoint) {A : Set (ColouredPainting χ)} (cl : IsPaintingClass χ A)
    (p : x ∈ A) (r : Rigid x) (z : Paid b0 Y χ.unionLE)
    (u : ∀ s t, F.on s t → colours Y s t)
    (e : ∀ s t, F.on s t → t ∈ A ∧ Rigid t ∧ ¬linear x t)
    (l : Low b0 cap F) (a : Selected b0 cap hd F x)
    (xc : (trios x).Nonempty) (fw : ∀ s t, F.on s t → Companions t.Γ ∧ samePairs x t) :
    Paid b0 F linear := by
  obtain ⟨n,hn,he,ω,hw,b⟩ := theorem_15_2_proof S Shat α cap χ x
  let B := 5 ^ (2 * x.Γ.E.ncard + 2) * (n+12)
  have g : Paid b0 (F.subset (Wide cap B)) infl := by
    obtain ⟨out,ins⟩ := a (n+12) (by omega) (he.add (by decide)) ω hw
    choose H g j using fun e : trios x => ins e.1 e.2
    refine Four.high (test := lost cap x (n+12)) out (by omega) (he.add (by decide))
      hw rfl z u ⟨Paint.join H,Good.join g,?_⟩ ?_
    · rintro s D d ⟨a,b,c,e,t,o⟩
      obtain ⟨K,p,l⟩ := j ⟨e,t⟩ s D d ⟨a,b,c,o⟩
      exact ⟨K,p,⟨_,l⟩⟩
    intro s D d
    have v := e s D.P d
    refine trio_loss ?_ xc (fw _ _ d).1 (fw _ _ d).2
    refine b D ?_ (fun h => v.2.2 (r _ h))
    rcases cl.similarly_oriented with h|⟨o,h⟩
    · exact Or.inl h
    refine Or.inr ⟨o,fun t m => h t ?_⟩
    rcases m with rfl|rfl
    · exact p
    exact v.1
  have k : Paid b0 (F.subset (Wide cap B)) linear := g.rename (f := id) (fun _ _ d => d)
    (fun s t t' d _ h => (e s t d.1).2.1 t' h)
  exact Paid.split k (l B) (Wide cap B) (fun _ _ d i => ⟨d,i⟩) (fun _ _ d i => ⟨d,i⟩)

#print axioms trio_residual

end Paint

end
end SCG.GMT
