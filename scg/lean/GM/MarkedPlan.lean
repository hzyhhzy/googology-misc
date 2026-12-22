import GM.MarkedRebuild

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
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

variable {ℒ : Set (RootedHypergraph α β)} {ℳ : Set (Hypergraph α β × Hypergraph α β)}
    {P₀ : UnlabeledPatchwork α β} {Hot : Set β}

variable {u : RootedHypergraph α β → β} {f : β → β} {C₀ D₀ : RootedHypergraph α β}

structure Record (H : Patchwork Ω α β) (Hot : Set β) (ℒ : Set (RootedHypergraph α β))
    (W : Form α β) (u : RootedHypergraph α β → β) : Prop where
  fine : IsFine H.G ℒ
  ordered : H.dom = H.G.edgeSet
  free : IsFree H
  heart : IsPatchworkHeart (H.relabel fun _ => ()) ℒ u W.base
  marks : ∀ g ∈ W.marks, ∃ C ∈ ℒ, u C = g ∧ Single H.G Hot C

structure AsEdge (H : Patchwork Ω α β) (Hot : Set β) (C : RootedHypergraph α β)
    (e : β) : Prop where
  all : C.vertexSet = C.rootSet
  hot : e ∈ Hot
  one : C.edgeSet = {e}
  ends : C.rootSet = H.G.ends e

structure Plan (H : Patchwork Ω α β) (Hot : Set β) (ℒ : Set (RootedHypergraph α β))
    (W : Form α β) (u : RootedHypergraph α β → β) (f : β → β) (t : β → Spin) : Prop
    extends Record H Hot ℒ W u where
  inj : InjOn f W.base.G.edgeSet
  off : FixedOff W.marks t
  fresh : ∀ g ∉ W.marks, f g ∉ H.G.edgeSet
  original : ∀ C ∈ ℒ, u C ∈ W.marks → AsEdge H Hot C (f (u C))
  order : ∀ g ∈ W.marks, H.μ (f g) = (t g).turn (W.base.μ g)
  patch : ∀ g ∈ W.marks, H.Δ (f g) = W.base.Δ g

section
omit [Preorder Ω]

theorem Record.loc (b : Record H Hot ℒ W u) : IsRootedLocation H.G ℒ :=
  b.heart.isRootedLocation

theorem Record.dom (b : Record H Hot ℒ W u) : W.base.dom = W.base.G.edgeSet :=
  (b.heart.dom_eq_image b.fine).trans (b.heart.edgeSet_eq_image b.fine).symm

theorem Record.real (b : Record H Hot ℒ W u) (g : β) (m : g ∈ W.marks) :
    ∃ e p, (∃ C ∈ ℒ, u C = g ∧ AsEdge H Hot C e) ∧ H.μ e = Spin.turn p (W.base.μ g) ∧
      H.Δ e = W.base.Δ g := by
  obtain ⟨C,k,rfl,j⟩ := b.marks g m
  obtain ⟨e,a,n,l⟩ := j.one
  have q := (b.loc.isComplemented k).le
  have r := q.edgeSet_subset (show e ∈ C.edgeSet from n ▸ mem_singleton _)
  have d := H.μ_set e (b.ordered ▸ r)
  have w : {v | v ∈ W.base.μ (u C)} = H.G.ends e := by rw [b.heart.μ_newEdge k]; exact l
  have z : {v | v ∈ H.μ e}.ncard = 3 := by rw [d,← l]; exact j.size
  obtain ⟨p,o⟩ := turn_lists (W.base.μ_nodup _ (b.dom ▸ W.subset m))
    (H.μ_nodup _ (b.ordered ▸ r)) (w.trans d.symm) z
  refine ⟨e,p,⟨C,k,rfl,j.all,a,n,l⟩,o,?_⟩
  rw [b.heart.Δ_newEdge k]
  exact free_eq (b.free _ r) (j.free (P₀ := H.relabel fun _ => ()) (fun e => b.free e) q)
    ((H.Δ_verts _ r).trans l.symm)

theorem Record.plan [Infinite β] (b : Record H Hot ℒ W u) :
    ∃ f t, Plan H Hot ℒ W u f t := by
  choose! g p r a l using b.real
  obtain ⟨y,i,d⟩ := exists_injOn_avoid W.base.G.edgeSet_finite H.G.edgeSet_finite
  let f : β → β := fun x => if x ∈ W.marks then g x else y x
  let t : β → Spin := fun x => if x ∈ W.marks then p x else 1
  have e : ∀ x ∈ W.marks, f x = g x := fun _ k => ite_eq_left k
  have h : ∀ x ∈ W.marks, g x ∈ H.G.edgeSet := by
    intro x m
    obtain ⟨C,q,_,o⟩ := r x m
    exact (b.loc.isComplemented q).le.edgeSet_subset (o.one ▸ mem_singleton _)
  refine ⟨f,t,b,?_,fun _ n => ite_eq_right n,?_,?_,?_,?_⟩
  · intro x hx z hz eq
    by_cases s : x ∈ W.marks <;> by_cases v : z ∈ W.marks <;>
      simp only [f,s,v,↓reduceIte] at eq
    · obtain ⟨C,q,r₁,w⟩ := r x s
      obtain ⟨D,j,r₂,w'⟩ := r z v
      have o : C = D := by
        by_contra ne
        have u₁ : g x ∈ C.edgeSet := w.one ▸ mem_singleton _
        exact ((b.loc.le_complement q j ne).edgeSet_subset u₁).2 (by rw [w'.one,eq]; rfl)
      exact r₁.symm.trans ((congrArg u o).trans r₂)
    · exact absurd (eq ▸ h x s) (d z)
    · exact absurd (eq ▸ h z v) (d x)
    exact i hx hz eq
  · intro x n
    simp only [f,n,↓reduceIte]
    exact d x
  · intro C m n
    obtain ⟨D,k,q,o⟩ := r _ n
    rw [e _ n]
    exact b.heart.injOn_newEdge k m q ▸ o
  · intro x m
    rw [e _ m,show t x = p x from ite_eq_left m]
    exact a _ m
  intro x m
  rw [e _ m]
  exact l _ m
end

#print axioms Record.plan

end Marked

end Halls

end
end SCG.GMT
