import GM.Interfaces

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
variable {θ : ℕ} {G : Patchwork Ω α β} {H : I → Patchwork Ω α β}

def large (θ : ℕ) (G : Patchwork Ω α β) :=
  ∃ t 𝒯, 4 * θ ≤ 3 * t ∧ GM10.IsTangle G.G.toHypergraph t 𝒯

def isolated (C : Family P (PartialPatchwork Ω α β)) (θ : ℕ) (s : P.Pt)
    (G : Patchwork Ω α β) : Prop :=
  ∃ (J : Type) (_ : LinearOrder J) (lam : Hypergraph α β × Hypergraph α β → J),
    GM10.IsTieBreaker G.G.toHypergraph lam ∧
    ∀ ⦃t 𝒯⦄, θ ≤ t → GM10.IsTangle G.G.toHypergraph t 𝒯 →
    ∃ L X, IsOmegaPlace (toPartialPatchwork G) L ∧ HasPlaceHeart (toPartialPatchwork G) L X ∧
      C.on s X ∧ Isolates G.G.toHypergraph lam θ 𝒯 (rootedLocationToLocation G.G L)

omit [Preorder Ω] in
theorem width_of_small (h : ¬large θ G) (p : 1 ≤ θ) (r : IsRootless G) :
    TreeWidthLE G.G (3*θ+1) := by
  let t := (4*θ+2)/3
  have v : 1 ≤ t := by omega
  have u : ∀ ⦃k L⦄, GM10.IsTangle G.G.toHypergraph k L → k < t := by
    intro k L a
    by_contra o
    exact h ⟨k,L,by omega,a⟩
  have b := theorem_2_2_proof G.G.toHypergraph v u
  have e : GM10.treeWidth G.G.toHypergraph ≤ (3*θ+1 : ℤ) := by omega
  obtain ⟨ι,i,S,σ,d,w⟩ := exists_isTreeDecomposition_treeDecompWidthPlusOne_eq G.G.toHypergraph
  let _ : Fintype ι := i
  obtain ⟨t₀⟩ := d.isTree.connected.nonempty
  apply treeWidthLE_of_hasPatchworkTreeWidthLE (P := G)
  refine ⟨ι,i,S,σ,t₀,d,?_,?_⟩
  · unfold GM10.treeDecompWidth
    rw [w]
    exact e
  rw [r]
  exact Set.empty_subset _

structure ChosenTree (H : I → Patchwork Ω α β) where
  key : I
  n : ℕ
  S : SimpleGraph (Fin n)
  σ : Fin n → Hypergraph α β
  td : GM10.IsTreeDecomposition (H key).G.toHypergraph S σ
  rot : GM18.IsRotund (H key).G.toHypergraph S σ
  proper : IsProper (H key).G.toHypergraph S σ

def plans (D : Family P I) (H : I → Patchwork Ω α β) (C : Family P (PartialPatchwork Ω α β)) :
    Family P (ChosenTree H) where
  on s t := D.on s t.key ∧ ∀ v X, IsPiece (toPartialPatchwork (H t.key)) t.S t.σ v X → C.on s X
  grow h g := ⟨D.grow h g.1,fun _ _ e => C.grow h (g.2 _ _ e)⟩

omit [Preorder Ω] in
theorem choose_tree (h : 1 ≤ θ) (i : I) (v : D.on s i) (r : IsRootless (H i))
    (b : (H i).IsRobust) (l : large θ (H i)) (e : isolated C θ s (H i)) :
    ∃ t, (plans D H (broaden C θ)).on s t ∧ t.key = i := by
  obtain ⟨J,j,lam,w,g⟩ := e
  let _ : LinearOrder J := j
  have a := @lemma_6_7_claim_4 α β Ω J j {X | (limited C θ).on s X} θ h
    (H i) r b lam w l
  have k := a (by
    intro t L p q
    obtain ⟨M,X,z,y,x,o⟩ := g p q
    exact ⟨M,X,z,y,⟨x,isolated_short r y o⟩,o⟩)
  obtain ⟨n,S,σ,_,d,p,u,v'⟩ := k
  exact ⟨⟨i,n,S,σ,d,u,p⟩,⟨v,v'⟩,rfl⟩

variable [Infinite β]

/-- Quantitative GM XVIII (6.7). No bound on the number of tangles,
or on the vertices of the original patchworks. -/
theorem guardedTangles {q : Prop} (h : 1 ≤ θ) (c : Guarded q b0 C)
    (wΩ : q → WellQuasiOrderedLE Ω) (wC : q → WellBehaved (support C))
    (y : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i))
    (r : ∀ s i, D.on s i → IsRootless (H i)) (b : ∀ s i, D.on s i → (H i).IsRobust)
    (e : ∀ s i, D.on s i → isolated C θ s (H i)) : Paid b0 D (Grove.sim H) := by
  let A := plans D H (broaden C θ)
  let q := fun t => ∃ s, A.on s t
  let J := Subtype q
  let F := fun x : J => H x.val.key
  have a : Paid b0 (A.cut q) (Grove.sim F) :=
    Grove.rotundBound (ι := fun x : J => Fin x.val.n)
      (S := fun x => x.val.S) (σ := fun x => x.val.σ) (H := F)
      (fun x => x.property) y (fun s x g => u s _ g.1)
      (Guarded.broaden c θ) wΩ (fun m => wb_broaden (wC m) θ) broad_roots
      (fun x => r _ _ x.property.choose_spec.1) (fun x => b _ _ x.property.choose_spec.1)
      (fun x => x.val.td) (fun x => x.val.rot) (fun x => x.val.proper) (fun _ _ g => g.2)
  refine Paid.casesOf (fun i => large θ (H i)) ?_ ?_
  · refine a.represent (fun i x => x.val.key = i.val) ?_ ?_
    · intro s i v
      obtain ⟨t,p,m⟩ := choose_tree h i.val (D := D) v (r s _ v) (b s _ v) i.property (e s _ v)
      exact ⟨⟨t,s,p⟩,p,m⟩
    intro i l x z g t d
    change Simulated (H x.val.key) (H z.val.key) at d
    rw [g,t] at d
    exact d
  exact treeWidthOn (D := D.cut (fun i => ¬large θ (H i))) (H := fun i => H i.val) (n := 3*θ+1) y
    (fun s i => u s i.val) (fun s i => b s i.val)
    (fun s i v => width_of_small i.property h (r s _ v))

theorem tangleBound (h : 1 ≤ θ) (c : Controlled b0 C) (y : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i))
    (r : ∀ s i, D.on s i → IsRootless (H i)) (b : ∀ s i, D.on s i → (H i).IsRobust)
    (e : ∀ s i, D.on s i → isolated C θ s (H i)) : Paid b0 D (Grove.sim H) := by
  exact guardedTangles h (q := False) c.guard False.elim False.elim y u r b e

#print axioms guardedTangles
#print axioms tangleBound

end
end SCG.GMT
