import SCGConnected

namespace SCG
noncomputable section
open scoped Classical
variable {V W I J : Type} {R : V → V → Prop} {S : W → W → Prop}
  {s t u : Set V} {x y z : V}
theorem Joined.union (a : Joined R s) (b : Joined R t)
    (r : ∀ x y, R x y → R y x) (e : Touches R s t) : Joined R (s ∪ t) := by
  obtain ⟨x,hx,y,hy,g⟩ := e
  refine ⟨⟨x,Or.inl hx⟩,?_⟩
  intro P step z hz p
  have l := a.go P (fun _ m _ n => step _ (Or.inl m) _ (Or.inl n))
  have k := b.go P (fun _ m _ n => step _ (Or.inr m) _ (Or.inr n))
  have same : P x ↔ P y := by
    rcases g with rfl|g
    · exact Iff.rfl
    exact ⟨step _ (Or.inl hx) _ (Or.inr hy) g,step _ (Or.inr hy) _ (Or.inl hx) (r _ _ g)⟩
  have v : P x := hz.elim (fun m => l _ m p _ hx) (fun m => same.mpr (k _ m p _ hy))
  exact fun w h => h.elim (l _ hx v w) (k _ hy (same.mp v) w)

theorem Joined.pair (r : ∀ x y, R x y → R y x) (e : R x y) : Joined R {x,y} :=
  (single _).union (single _) r ⟨x,rfl,y,rfl,Or.inr e⟩

def cluster (R : V → V → Prop) (s : Set V) (x : V) : Set V :=
  {y | ∃ t, t ⊆ s ∧ Joined R t ∧ x ∈ t ∧ y ∈ t}

theorem cluster_sub (R : V → V → Prop) (s : Set V) (x : V) : cluster R s x ⊆ s := by
  rintro y ⟨t,h,_,_,m⟩
  exact h m

theorem cluster_self (h : x ∈ s) : x ∈ cluster R s x :=
  ⟨{x},Set.singleton_subset_iff.mpr h,Joined.single _,rfl,rfl⟩

theorem joined_cluster (h : x ∈ s) : Joined R (cluster R s x) := by
  have reach (y : V) (n : y ∈ cluster R s x) :
      ∃ t, t ⊆ cluster R s x ∧ Joined R t ∧ x ∈ t ∧ y ∈ t := by
    obtain ⟨t,sub,u,a,b⟩ := n
    exact ⟨t,fun _ m => ⟨t,sub,u,a,m⟩,u,a,b⟩
  refine ⟨⟨_,cluster_self h⟩,?_⟩
  intro P step a pa u b pb
  obtain ⟨t,st,k,v,w⟩ := reach _ pa
  obtain ⟨t',st',k',v',w'⟩ := reach _ pb
  have m := k.go P (fun _ i _ j => step _ (st i) _ (st j)) a w u x v
  exact k'.go P (fun _ i _ j => step _ (st' i) _ (st' j)) x v' m b w'

theorem cluster_same (h : y ∈ cluster R s x) :
    cluster R s y = cluster R s x := by
  have spread {x y : V} (h : y ∈ cluster R s x) : cluster R s x ⊆ cluster R s y := by
    have hx := h
    obtain ⟨t,u,_,a,_⟩ := h
    exact fun _ k => ⟨_,cluster_sub ..,joined_cluster (u a),hx,k⟩
  have e : x ∈ cluster R s y := by
    obtain ⟨t,u,j,a,b⟩ := h
    exact ⟨t,u,j,b,a⟩
  exact Set.Subset.antisymm (spread e) (spread h)

theorem cluster_add (r : ∀ x y, R x y → R y x) (a : x ∈ cluster R s z)
    (e : R x y) (n : y ∈ s) : y ∈ cluster R s z := by
  rw [← cluster_same a]
  exact ⟨{x,y},Set.insert_subset (cluster_sub R s z a) (Set.singleton_subset_iff.mpr n),
    Joined.pair r e,by simp,by simp⟩

theorem Joined.exit (h : Joined R s) (r : ∀ x y, R x y → R y x)
    (hx : x ∈ s ∩ t) (hy : y ∈ s) (ny : y ∉ t) :
    ∃ i ∈ cluster R (s ∩ t) x, ∃ j ∈ s, j ∉ t ∧ R i j := by
  have ne : y ∉ cluster R (s ∩ t) x := fun e => ny (cluster_sub _ _ _ e).2
  obtain ⟨i,_,j,v,a,b,c⟩ := h.across (P := (· ∈ cluster R (s ∩ t) x))
    hx.1 hy (cluster_self hx) ne
  exact ⟨i,b,j,v,fun e => c (cluster_add r b a ⟨v,e⟩),a⟩

#print axioms Joined.exit

end
end SCG
