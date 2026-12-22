import GM.MarkedPrice
import GraphMinor.GM20.Section10b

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

variable {G₀ C₀ D₀ : RootedHypergraph α β} {ι : Type} {X : ι → Hypergraph α β}
    {Z₀ : Set α} {part : RootedHypergraph α β → Set (RootedHypergraph α β)}

theorem list_size {l : List α} (h : l.Nodup) :
    {v | v ∈ l}.ncard = l.length := by
  have e : {v | v ∈ l} = (l.toFinset : Set α) := by ext; simp
  rw [e,ncard_coe_finset,List.toFinset_card_of_nodup h]

theorem turn_lists {l r : List α} (x : l.Nodup) (y : r.Nodup)
    (q : {v | v ∈ l} = {v | v ∈ r}) (k : {v | v ∈ r}.ncard = 3) :
    ∃ p : Spin, r = p.turn l := by
  have j : l.length = 3 := (list_size x).symm.trans (q ▸ k)
  have m : r.length = 3 := (list_size y).symm.trans k
  have a : ∀ i : Fin 3, ∃ t : Fin 3,
      r[i.val]'(m.symm ▸ i.isLt) = l[t.val]'(j.symm ▸ t.isLt) := by
    intro i
    have b : r[i.val]'(m.symm ▸ i.isLt) ∈ {v | v ∈ l} := by
      rw [q]
      exact List.getElem_mem _
    obtain ⟨n,h,e⟩ := List.getElem_of_mem b
    exact ⟨⟨n,by omega⟩,e.symm⟩
  choose f w using a
  have i : Function.Injective f := by
    intro a b d
    have e := w a
    rw [d,← w b] at e
    have h := y.get_inj_iff.mp (show r.get ⟨a.val,_⟩ = r.get ⟨b.val,_⟩ from e)
    exact Fin.ext (congrArg (@Fin.val r.length) h)
  let p : Spin := Equiv.ofBijective f (Finite.injective_iff_bijective.mp i)
  refine ⟨p,List.ext_getElem (by rw [Spin.length,m,j]) ?_⟩
  intro n h g
  rw [Spin.at3 p j n g]
  exact w ⟨n,by omega⟩

theorem free_eq {Δ Δ' : Patch α} (h : Δ.IsFree) (g : Δ'.IsFree)
    (e : Δ.verts = Δ'.verts) : Δ = Δ' := by
  refine Patch.ext_of e ?_
  ext K
  constructor
  · intro m
    exact g _ (e ▸ Δ.isGrouping _ m) ((Δ.verts_eq _ m).trans e)
  intro m
  exact h _ (e ▸ Δ'.isGrouping _ m) ((Δ'.verts_eq _ m).trans e.symm)

theorem grouping_reach {F : (⊤ : SimpleGraph α).Subgraph}
    (u : IsGrouping Z₀ F) {x y : α} (n : x ≠ y) :
    F.spanningCoe.Reachable x y ↔ F.Adj x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    suffices x = y ∨ F.Adj x y from this.resolve_left n
    clear n
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ e ih =>
      by_cases a : x = c
      · exact Or.inl a
      right
      rcases ih with rfl|i
      · exact e
      exact (isGrouping_iff.mp u).2 _ _ _ a i e
  intro h
  exact Relation.ReflTransGen.single h

theorem Single.free (u : Single P₀.G Hot C₀) (h : IsFree P₀)
    (m : C₀.toHypergraph ≤ P₀.G.toHypergraph) : (feasibleGroupings (P₀.restrict C₀)).IsFree := by
  refine isFree_feasibleGroupings h m ?_
  intro K b l
  refine ⟨K.spanningCoe,?_,fun _ _ _ _ n => grouping_reach b n⟩
  intro x y r
  change K.Adj x y at r
  obtain ⟨e,_,t,f⟩ := u.one
  have a : e ∈ C₀.edgeSet := t ▸ mem_singleton _
  have s : K.verts = C₀.ends e := l.trans (f.trans (m.ends_eq _ a))
  exact ⟨r.ne,e,show x ∈ C₀.ends e from s ▸ K.edge_vert r,
    show y ∈ C₀.ends e from s ▸ K.edge_vert r.symm⟩

#print axioms Single.free
#print axioms turn_lists

end Marked

end Halls

end
end SCG.GMT
