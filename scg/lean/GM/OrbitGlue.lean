import GM.OrbitHeart

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
namespace Motion
variable {A : Motion Ω} {B : Motion Φ} {R S T : Patchwork Ω α β} {t u : β → Spin}

variable {L L' : Set (RootedHypergraph α β)} {n n' : RootedHypergraph α β → β}
  {X X' : Patchwork (DisjointUnionQuasiOrder Ω Φ) α β}
  {v : α → Set α} {g : β → β}

omit [Preorder Ω] in
theorem paste (h : IsRootedLocation R.G L) (t : β → Spin)
    (u : L → β → Spin) :
    ∃ r : β → Spin, (∀ e ∈ (rootedLocationCore R.G L).edgeSet, r e = t e) ∧
      ∀ X : L, ∀ e ∈ X.val.edgeSet, r e = u X e := by
  let p := fun e => ∃ X : L, e ∈ X.val.edgeSet
  let r (e : β) := if h : p e then u h.choose e else t e
  refine ⟨r,fun e d => dite_eq_right ?_,fun X e d => ?_⟩
  · rintro ⟨X,k⟩
    exact (mem_rootedLocationCore_edgeSet_iff.mp d).2 _ X.property k
  have k : p e := ⟨X,d⟩
  have l : k.choose = X := by
    apply Subtype.ext
    by_contra g
    exact ((h.le_complement k.choose.property X.property g).edgeSet_subset k.choose_spec).2 d
  unfold r
  rw [dite_eq_left k,l]

omit [Preorder Ω] in
theorem agree (h : ∀ e ∈ R.G.edgeSet, t e = u e) :
    (A.roll t R).Agrees (A.roll u R) := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,?_⟩
  · intro e d
    rw [μ,μ,h e d]
  intro e d
  rw [φ,φ,h e d]

theorem replay (h : IsPlaceHeart (toPartialPatchwork R) L n (strip X))
    (k : IsPlaceHeart (toPartialPatchwork S) L' n' (strip X'))
    (d : ∀ H ∈ L, ∀ H' ∈ L', ∀ x y : Φ, X.φ (n H) = Sum.inr x →
      X'.φ (n' H') = Sum.inr y → x ≤ y → A.flex (R.restrict H) (S.restrict H'))
    (b : (A.plus Φ).flex X X') : A.flex R S := by
  obtain ⟨t,v,g,r⟩ := b
  let U := (A.plus Φ).roll t X
  have old (e) (j : e ∈ (rootedLocationCore R.G L).edgeSet) :
      U.φ e = Sum.inl (A.act (t e) (R.φ e)) := by
    have a : X.φ e = Sum.inl (R.φ e) := real (h.φ_core j)
    unfold U
    rw [φ,a]
    rfl
  have reach : ∀ H : L, ∃ H' ∈ L', g (n H.val) = n' H' ∧
      A.flex (R.restrict H.val) (S.restrict H') := by
    intro H
    have e : n H.val ∈ X.G.edgeSet := h.edgeSet_eq.symm ▸ Or.inr ⟨_,H.property,rfl⟩
    obtain ⟨x,m⟩ := fake (x := X.φ (n H.val)) (h.φ_newEdge H.property)
    have a : U.φ (n H.val) = Sum.inr x := by unfold U; rw [φ,m]; rfl
    have l : U.φ (n H.val) ≤ X'.φ (g (n H.val)) := r.1.φ_le _ e
    rw [a] at l
    have c : g (n H.val) ∈ (strip X').G.edgeSet := r.1.edge_mem _ e
    rw [k.edgeSet_eq] at c
    rcases c with c|⟨H',c,w⟩
    · have z : X'.φ (g (n H.val)) = Sum.inl (S.φ _) := real (k.φ_core c)
      rw [z] at l
      nomatch l
    obtain ⟨y,p⟩ := fake (x := X'.φ (n' H')) (k.φ_newEdge c)
    refine ⟨_,c,w.symm,d _ H.property _ c _ _ m p ?_⟩
    rw [← w,p] at l
    cases l
    assumption
  choose dest good eq u q using reach
  obtain ⟨b,c,f⟩ := paste (R := R) h.isRootedLocation t u
  refine ⟨b,simulated_toPartialPatchwork_iff.mp
    (theorem_5_7_proof (rolled h A c) k (expansion r) ?_ ?_)⟩
  · intro e H i j z
    have m : U.φ e ≤ X'.φ (g e) := r.1.φ_le _ i
    obtain ⟨y,p⟩ := fake (x := X'.φ (n' H)) (k.φ_newEdge j)
    rw [z,p] at m
    change e ∈ (strip X).G.edgeSet at i
    rw [h.edgeSet_eq] at i
    rcases i with i|⟨B,l,d⟩
    · rw [old _ i] at m
      nomatch m
    exact ⟨_,l,d.symm⟩
  intro H i
  let J : L := ⟨H,i⟩
  refine ⟨_,good J,eq J,?_⟩
  have a : (A.roll b (R.restrict H)).Agrees (A.roll (u J) (R.restrict H)) :=
    agree (f J)
  exact simulated_toPartialPatchwork_iff.mpr ((simulated_of_agrees a).trans (q J))

#print axioms replay

end Motion

end
end SCG.GMT
