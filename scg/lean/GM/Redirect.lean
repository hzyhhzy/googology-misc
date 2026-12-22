import GM.Approach

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
omit [Fintype V]

namespace Approach
variable {t : Approach G r x A B}

structure Across (t : Approach G r x A B) (k : Slot) (E : Set V) : Prop where
  sub : B ⊆ E
  safe : E ⊆ deep G r \ A
  start : x ∉ E
  join : Joined G.Adj E
  near : Cubic.near G x E
  sep : ∀ i, k ≠ i → Disjoint E (t.limb i)

theorem Across.extend (c : Joined G.Adj D) (l : B ⊆ D) (h : D ⊆ deep G r \ A)
    (n : x ∉ D) (d : ∀ i, Disjoint D (t.limb i))
    (m : y ∈ D) (w : stops G x (t.limb k) y) : ∃ E, Across t k E := by
  obtain ⟨E,i,j,u,b⟩ := (t.good k).finish w m c
  refine ⟨E,l.trans i,j.trans (union_subset h (fun _ e => ?_)),
    fun e => (j e).elim n (t.start k),u,b,?_⟩
  · exact ⟨(t.inside _ e).1,fun a => (t.inside _ e).2 (Or.inl a)⟩
  exact fun i n => (disjoint_union_left.mpr ⟨d i,t.sep n⟩).mono_left j

theorem landB (s : Sides G r A B) (u : x ∈ off G r A B)
    (m : t.tip k ∈ B) : ∃ E, Across t k E :=
  Across.extend s.right Subset.rfl (fun _ h => ⟨s.high h,disjoint_left.mp s.diff.symm h⟩)
    (fun h => u.2 (Or.inr h))
    (fun _ => disjoint_left.mpr fun _ a b => (t.inside _ b).2 (Or.inr a)) m (t.touch k)

/-- Reach the union of the three prefixes for the first time from B,
while avoiding A. If the contact is x itself any prefix may be released. -/
theorem redirect (t : Approach G r x A B) (s : Sides G r A B)
    (p : Pruned G r A) (u : x ∈ off G r A B) :
    ∃ k E, Across t k E := by
  let T := {y | y ≠ x ∧ ∀ i, y ∉ t.limb i}
  have w : B ⊆ (deep G r \ A) ∩ T := by
    intro y a
    exact ⟨⟨s.high a,disjoint_left.mp s.diff.symm a⟩,fun e => u.2 (Or.inr (e ▸ a)),
      fun i d => (t.inside _ d).2 (Or.inr a)⟩
  obtain ⟨z,h⟩ := s.right.some
  have f : x ∈ deep G r \ A := ⟨u.1,fun e => u.2 (Or.inl e)⟩
  obtain ⟨y,d,b,_,n,a⟩ := p.far.exit sym (w h) f (fun m => m.1 rfl)
  let D := cluster G.Adj ((deep G r \ A) ∩ T) z
  have m : D ⊆ (deep G r \ A) ∩ T := cluster_sub ..
  have q : B ⊆ D := fun _ b => ⟨B,w,s.right,h,b⟩
  have b' : ∃ i, stops G x (t.limb i) y := by
    by_cases l : b = x
    · exact ⟨0,Or.inl (l ▸ a.symm)⟩
    obtain ⟨i,j⟩ : ∃ i, b ∈ t.limb i := by_contradiction fun k =>
      n ⟨l,fun i j => k ⟨i,j⟩⟩
    exact ⟨i,Or.inr ⟨b,j,a⟩⟩
  obtain ⟨k,b⟩ := b'
  exact ⟨k,Across.extend (joined_cluster (w h)) q (m.trans inter_subset_left)
    (fun h => (m h).2.1 rfl)
    (fun i => disjoint_left.mpr fun _ h => (m h).2.2 i) d b⟩

#print axioms redirect

end Approach

end Cubic

end
end SCG.GMT
