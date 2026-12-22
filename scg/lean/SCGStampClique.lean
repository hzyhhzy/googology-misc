import SCGArc

namespace SCG.Graph.Cylinder
noncomputable section
open Finset
open scoped Classical
variable {s : ℕ}
open Scale

namespace Stamp
variable {S : Stamp s}
variable {V W I L : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {a : S.Space → V} {d : Axis I L} {π : W → I} {i : I} {t : Set W}

def arcBase (S : Stamp s) (a : S.Space → V) (i : Fin S.chords) :=
  block (a ∘ Sum.inl) (Set.range (S.arc i))

def group (S : Stamp s) (a : S.Space → V) (i : Fin S.chords) :=
  S.arcBase a i ∪ {v | ∃ j b, a (.inr (S.cord i j b)) = v}

theorem group_link (u : View S.panel.graph G a) (i : Fin S.chords) :
    Joined G.Adj (S.group a i) := by
  have base := (Panel.mesh u).connected (S.arc_joined i)
  have sub : S.arcBase a i ⊆ S.group a i := Set.subset_union_left
  have neighbor (v : V) (h : v ∈ S.group a i) :
      ∃ w ∈ S.arcBase a i, Close G.Adj v w := by
    rcases h with h|⟨j,b,rfl⟩
    · exact ⟨_,h,Or.inl rfl⟩
    obtain ⟨r,e⟩ := S.cord_foot i j b
    have f := Panel.incident u (S.cord i j b) false
    rw [e] at f
    exact ⟨_,⟨_,⟨r,rfl⟩,0,rfl⟩,Or.inr ⟨0,congrArg Prod.fst f⟩⟩
  refine ⟨base.some.mono sub,?_⟩
  intro P h v hv p w hw
  obtain ⟨x,m,e⟩ := neighbor v hv
  obtain ⟨y,n,g⟩ := neighbor w hw
  have x1 : P x := e.elim (fun a => a ▸ p) (fun a => h _ hv _ (sub m) a p)
  have y1 : P y := base.go P (fun _ r _ t => h _ (sub r) _ (sub t)) _ m x1 _ n
  exact g.elim (fun a => a.symm ▸ y1) (fun a => h _ (sub n) _ hw a.symm y1)

theorem group_apart (u : View S.panel.graph G a) {i j : Fin S.chords} {v : V}
    (l : v ∈ S.group a i) (r : v ∈ S.group a j) : i = j := by
  rcases l with ⟨_,⟨x,rfl⟩,k,rfl⟩|⟨b,c,rfl⟩ <;>
    rcases r with ⟨_,⟨y,rfl⟩,w,e⟩|⟨p,q,e⟩
  · exact (arc_inj (Prod.mk.inj (Sum.inl.inj (u.inj e))).1).1.symm
  · cases u.inj e
  · cases u.inj e
  exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (u.inj e)))).1.symm

def Wired (S : Stamp s) (G : Graph V) (a : S.Space → V) :=
  ∀ i j, G.Adj (a (.inr (S.cord i j false))) (a (.inr (S.cord j i true)))

def complete (u : View S.panel.graph G a) (w : S.Wired G a) :
    Minor (Clique (Fin S.chords)) G.Adj where
  part := S.group a
  connected := group_link u
  apart := group_apart u
  edge i j _ := ⟨_,Or.inr ⟨j,false,rfl⟩,_,Or.inr ⟨i,true,rfl⟩,Or.inr (w i j)⟩

theorem group_large (S : Stamp s) (a : S.Space → V) (i : Fin S.chords) :
    allowance s < mass ((a ∘ Sum.inl) ⁻¹' S.group a i) := by
  have l : allowance s < length s := by have := span_big s; unfold length; omega
  refine l.trans_le ((Fintype.card_fin _).symm.le.trans ?_)
  apply mass.lift (fun j => (S.arc i j,(0 : Corner)))
  · exact fun _ _ e => (arc_inj (Prod.mk.inj e).1).2
  exact fun j => Or.inl ⟨_,⟨j,rfl⟩,0,rfl⟩

variable [Fintype V] [Fintype W]

theorem clique_blocks (u : View S.panel.graph G a) (v : Routing G H f)
    (w : S.Wired G a) (special : S.special)
    (k : Faces H d π i s (allowance s) (f ∘ (a ∘ Sum.inl)))
    (h : Around H d π i s t) (e : H.Enclosure t s) : False := by
  have c := k.clique h e v (complete u w) (S.group_large a)
  rw [Fintype.card_fin,chords,if_pos special] at c
  exact not_le.mpr (m_big _) c

#print axioms clique_blocks

end Stamp

end
end SCG.Graph.Cylinder
