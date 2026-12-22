import GM.Interior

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

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}

def marks (x : ColouredPainting χ) : Set (α ⊕ α) :=
  ((fun e => Sum.inl (x.φ e)) '' {e | e ∈ x.Γ.E ∧ Painting.IsInternal e ∧ (tilde e).ncard = 2}) ∪
  ((fun e => Sum.inr (x.φ e)) '' {e | e ∈ x.Γ.E ∧ Painting.IsInternal e ∧ (tilde e).ncard = 3})

theorem marks_finite (x : ColouredPainting χ) : Set.Finite (marks x) :=
  by
    unfold marks
    apply Set.Finite.union <;> apply Set.Finite.image <;>
      exact x.Γ.finite_edges.subset (fun _ m => m.1)

theorem in_marks (h : T.Allows s x) {q : α ⊕ α} (e : q ∈ marks x) : T.main.on s q := by
  rcases e with ⟨e,⟨u,i,k⟩,rfl⟩|⟨e,⟨u,i,k⟩,rfl⟩
  · exact h.two _ u i k
  exact h.three _ u i k

def Palette.cut (T : Palette P χ) (q : α ⊕ α) :=
  T.main.subset (fun y => ¬insideRel χ q y)

def Drops (T : Palette P χ) (cap : IsCappedSurface S Shat)
    (x : ColouredPainting χ) (b : O) :=
  ∀ q ∈ marks x, ∃ e < Λ, cost cap e ≤ b ∧ Nonempty (Meter (T.cut q) (insideRel χ) e)

theorem Drops.pull (h : Drops T cap x b) (f : Base P Q) : Drops (T.pull f) cap x b := by
  intro q k
  obtain ⟨e,u,r,⟨m⟩⟩ := h _ k
  exact ⟨e,u,r,⟨m.pull f⟩⟩

/-- One price works simultaneously for every internal flaw of this first
painting, even when the palette initially had zero capacity. -/
theorem Account.drop (m : Account T d) (cap : IsCappedSurface S Shat) (u : d < Λ)
    (h : T.Allows s x) :
    ∃ b < cost cap d, Visible (internal b) (future s) ∧
      Drops (T.pull (forgetState s)) cap x b := by
  have : Finite (marks x) := (marks_finite x).to_subtype
  by_cases p : 0 < d
  · obtain ⟨e,v,w,o⟩ := m.main.finitely (s := s) p (fun q : marks x => q.val)
      (fun q => in_marks h q.property)
    have g := v.trans u
    refine ⟨cost cap e,reserve_strict _ v,
      internal_vis (fun t => reserve_name _ (w.mono le_rfl (P.grow t.property)))
        (reserve_lt g _),?_⟩
    intro q k
    exact ⟨_,(m.main.drop (in_marks h k)).trans u,(reserve_strict _).monotone (o ⟨q,k⟩),
      ⟨m.main.next (in_marks h k)⟩⟩
  refine ⟨0,reserve_pos _ _,internal_vis (fun _ => Hull.zero) (Ω_pos _),?_⟩
  exact fun _ k => (p (bot_le.trans_lt (m.main.drop (in_marks h k)))).elim

#print axioms Account.drop

end Paint

end
end SCG.GMT
