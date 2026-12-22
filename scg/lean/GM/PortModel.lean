import SCGMinorTop
import SCGGoodPair
import SCGJoinedLift
import GraphMinor.Minor.Basic

/-! The port graph used for SCG and the Mathlib multigraph used in GraphMinor
have different ambient vertex and edge types.  Encode each ordered adjacent
pair by one edge. Duplicating an edge is harmless in the direction used here. -/

namespace SCG.GMT
noncomputable section

open GraphMinor
variable {m n : ℕ} {G : SCG.Graph (Fin m)} {H : SCG.Graph (Fin n)}

abbrev Multi := _root_.Graph ℕ (ℕ × ℕ)

def decodeAdj (G : SCG.Graph (Fin m)) (x y : ℕ) :=
  ∃ u v, G.Adj u v ∧ u.val = x ∧ v.val = y

def present (G : SCG.Graph (Fin m)) : Multi where
  vertexSet := Set.range (Fin.val (n := m))
  IsLink p x y := decodeAdj G p.1 p.2 ∧ ((x,y) = p ∨ (y,x) = p)
  isLink_symm _ _ := {symm := fun _ _ h => ⟨h.1,h.2.symm⟩}
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ u v x y ⟨_,rfl|rfl⟩ ⟨_,e|e⟩ <;> cases e <;> simp
  left_mem_of_isLink := by
    rintro p x y ⟨h,rfl|rfl⟩ <;> obtain ⟨a,b,_,rfl,rfl⟩ := h
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

theorem finite_nodes (G : SCG.Graph (Fin m)) : (present G).vertexSet.Finite :=
  Set.finite_range _

theorem finite_edges (G : SCG.Graph (Fin m)) : (present G).edgeSet.Finite := by
  refine (Set.finite_range (fun z : Fin m × Fin m => (z.1.val,z.2.val))).subset ?_
  intro p h
  obtain ⟨_,_,⟨x,y,_,r,t⟩,_⟩ := (present G).exists_isLink_of_mem_edgeSet h
  exact ⟨(x,y),Prod.ext r t⟩

theorem adj (a b : Fin m) (h : (present G).Adj a.val b.val) : G.Adj a b := by
  obtain ⟨_,d,rfl|rfl⟩ := h
  · obtain ⟨x,y,h,e,k⟩ := d
    exact Fin.ext e ▸ Fin.ext k ▸ h
  obtain ⟨x,y,h,e,k⟩ := d
  exact Fin.ext k ▸ Fin.ext e ▸ h.symm

variable {η : ℕ → Set ℕ} {ε : ℕ × ℕ → ℕ × ℕ}
  (d : IsMinorModel (present G) (present H) η ε)
include d

theorem lift_join (v : Fin m) : Joined H.Adj (Fin.val ⁻¹' η v.val) := by
  have a : v.val ∈ (present G).vertexSet := ⟨_,rfl⟩
  obtain ⟨K,l,e,s,b⟩ := d.connected v.val a
  have j : Joined K.Adj K.vertexSet :=
    Joined.of_reach _ s b (fun _ _ h => h.right_mem)
  rw [e] at j
  apply j.pull Fin.val_injective (d.vertex_subset v.val a)
  exact fun x y r => adj x y (r.mono (l.trans _root_.Graph.deleteEdges_le))

theorem lift_touch (v w : Fin m) (h : G.Adj v w) :
    Touches H.Adj (Fin.val ⁻¹' η v.val) (Fin.val ⁻¹' η w.val) := by
  have a : v.val ∈ (present G).vertexSet := ⟨v,rfl⟩
  have b : w.val ∈ (present G).vertexSet := ⟨w,rfl⟩
  let e := (v.val,w.val)
  have t : (present G).IsLink e v.val w.val :=
    ⟨⟨v,w,h,rfl,rfl⟩,Or.inl rfl⟩
  obtain ⟨x,hx,y,xy⟩ := (d.inc_iff _ a _ t.edge_mem).mp ⟨w.val,t⟩
  obtain ⟨z,hz,u,zu⟩ := (d.inc_iff _ b _ t.edge_mem).mp ⟨v.val,t.symm⟩
  have k : Touches (present H).Adj (η v.val) (η w.val) := by
    refine ⟨x,hx,z,hz,?_⟩
    rcases zu.left_eq_or_eq xy with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr ⟨_,xy⟩
  exact k.pull Fin.val_injective (d.vertex_subset _ a) (d.vertex_subset _ b) adj

def portModel : Minor G.Adj H.Adj where
  part v := Fin.val ⁻¹' η v.val
  connected := lift_join d
  apart := by
    intro v w z l r
    apply Fin.ext
    by_contra e
    exact Set.disjoint_left.mp (d.vertex_disjoint _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ e) l r
  edge := lift_touch d

omit d in
theorem of_minor (h : IsIsoMinor (present G) (present H)) (s : G.Simple) : G.Top H := by
  obtain ⟨_,_,a⟩ := exists_isMinorModel_of_isIsoMinor (finite_nodes H) (finite_edges H) h
  exact s.top (portModel a)

def chart (x : SimpleCode) := present x.val.snd

omit d in
theorem reflects (x y : SimpleCode) (h : IsIsoMinor (chart x) (chart y)) : simple x y :=
  of_minor h x.property

#print axioms reflects

end
end SCG.GMT
