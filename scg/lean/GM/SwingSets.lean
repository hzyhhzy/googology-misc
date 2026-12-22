import GM.Redirect

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
structure Opened (G : SCG.Graph V) (r x : V) (C : Set V) : Prop where
  deep : C ⊆ Cubic.deep G r
  skip : x ∉ C
  join : Joined G.Adj C
  adj : near G x C

theorem turn_sets (g : Sound G) (u : x ∈ deep G r)
    (d : Opened G r x D) (e : Opened G r x E) (f : Opened G r x F)
    (de : Disjoint D E) (df : Disjoint D F) (ef : Disjoint E F)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (h : near G (N G r i) D) (l : near G (N G r j) E) (m : near G (N G r k) E)
    (t : ∀ i, near G (N G r i) F) : both G x r := by
  obtain ⟨y,z,q⟩ := d.adj
  have w (i) : N G r i ≠ x := fun e => u.2 ⟨i,e⟩
  have n (i) : N G r i ∉ D := far d.deep (adj _ _ _)
  have ij := (g.inj r).ne a
  have ik := (g.inj r).ne b
  exact swing g q (adj _ _ _) (adj _ _ _) (adj _ _ _)
    (last_step g d.deep d.join (w i) d.skip z (adj _ _ _) h) e.deep f.deep e.join f.join
    (disjoint_insert_left.mpr ⟨far e.deep (adj _ _ _),de⟩)
    (disjoint_insert_left.mpr ⟨far f.deep (adj _ _ _),df⟩) ef (w j) (w k)
    (fun q => q.elim ij.symm (n j)) (fun q => q.elim ik.symm (n k))
    e.skip f.skip e.adj f.adj l m (t _) (t _) ij ik ((g.inj r).ne c)

theorem choose_sides (g : Sound G) (u : x ∈ deep G r)
    (p : Pruned G r A) (s : Sides G r A B) {w z : V}
    (d : Opened G r x D) (e : Opened G r x E) (f : Opened G r x F)
    (de : Disjoint D E) (df : Disjoint D F) (ef : Disjoint E F)
    (h : Gate G A w z C) (l : C ⊆ E) (m : A \ C ⊆ D) (t : B ⊆ F)
    (a : wide G r C) : both G x r := by
  obtain ⟨i,j,k,ij,ik,jk,b,c,v⟩ := h.indices p g a
  exact turn_sets g u d e f de df ef ij ik jk (b.mono m) (c.mono l) (v.mono l)
    (fun i => (s.hitB i).mono t)

namespace Approach
variable {t : Approach G r x A B}

omit [Fintype V] in
theorem open_limb (t : Approach G r x A B) (s : Sides G r A B) (u : x ∈ off G r A B)
    (q : C ⊆ A) (w : Joined G.Adj C) (m : t.tip i ∈ C) :
    ∃ D, C ⊆ D ∧ D ⊆ C ∪ t.limb i ∧ Opened G r x D := by
  obtain ⟨D,l,h,d,b⟩ := (t.good i).finish (t.touch i) m w
  exact ⟨_,l,h,h.trans (union_subset (q.trans s.low)
    (fun _ a => (t.inside _ a).1)),fun e => (h e).elim
    (fun a => u.2 (Or.inl (q a))) (t.start i),d,b⟩

omit [Fintype V] in
theorem sep_side (t : Approach G r x A B) (q : C ⊆ A) (i : Slot) :
    Disjoint C (t.limb i) :=
  disjoint_left.mpr fun _ h b => (t.inside _ b).2 (Or.inl (q h))

theorem through (t : Approach G r x A B) (g : Sound G) (s : Sides G r A B)
    (p : Pruned G r A) (u : x ∈ off G r A B)
    (a : t.tip i ∈ A) (b : t.tip j ∈ A) (n : i ≠ j)
    (e : t.Across k F) (ki : k ≠ i) (kj : k ≠ j) : both G x r := by
  obtain ⟨z,C,h,l⟩ := p.towards g a b (t.distinct.ne n)
  obtain ⟨D,d₁,d₂,d⟩ := t.open_limb s u sdiff_subset (h.swap.side p.join) h.src
  obtain ⟨E,e₁,e₂,m⟩ := t.open_limb s u h.sub (h.side p.join) l
  have f : Opened G r x F := ⟨e.safe.trans sdiff_subset,e.start,e.join,e.near⟩
  have fa : Disjoint F A := disjoint_left.mpr fun _ a => (e.safe a).2
  have df : Disjoint D F :=
    ((disjoint_union_right.mpr ⟨fa.mono_right sdiff_subset,e.sep i ki⟩).mono_right d₂).symm
  have ef : Disjoint E F :=
    ((disjoint_union_right.mpr ⟨fa.mono_right h.sub,e.sep j kj⟩).mono_right e₂).symm
  have de : Disjoint D E := by
    refine Disjoint.mono d₂ e₂ (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨?_,t.sep_side sdiff_subset _⟩,disjoint_union_right.mpr
       ⟨(t.sep_side h.sub _).symm,t.sep n⟩⟩)
    exact disjoint_left.mpr fun _ a => a.2
  rcases h.wide_side p g with v|v
  · exact choose_sides g u.1 p s d m f de df ef h e₁ d₁ e.sub v
  refine choose_sides g u.1 p s m d f de.symm ef df h.swap d₁ ?_ e.sub v
  exact fun _ r => e₁ (by_contradiction fun k => r.2 ⟨r.1,k⟩)

#print axioms through
end Approach

end Cubic

end
end SCG.GMT
