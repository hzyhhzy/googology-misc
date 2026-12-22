import SCGCluster
import SCGUncross

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
open Finset

variable [Fintype V]

theorem rim_sep (k : Disjoint s t) : Disjoint (G.rim s) (G.rim t) := by
  rw [disjoint_left]
  intro p a b
  exact Set.disjoint_left.mp k (mem_rim.mp a).1 (mem_rim.mp b).1

theorem width_join (k : Disjoint s t) (a : Touches G.Adj s t) :
    G.width (s ∪ t) + 2 ≤ G.width s + G.width t := by
  obtain ⟨x,hx,y,hy,rfl|⟨i,rfl⟩⟩ := a
  · exact (Set.disjoint_left.mp k hx hy).elim
  let p : Dart V := (x,i)
  have d : G.Out s p := ⟨hx,fun r => Set.disjoint_left.mp k r hy⟩
  have e : G.Out t (G.mate p) :=
    ⟨hy,by rw [G.flip]; exact fun r => Set.disjoint_left.mp k hx r⟩
  have g : Disjoint (G.rim (s ∪ t)) ({p,G.mate p} : Finset (Dart V)) := by
    rw [disjoint_left]
    intro q h u
    rcases mem_insert.mp u with rfl|v
    · exact (mem_rim.mp h).2 (Or.inr hy)
    rw [mem_singleton.mp v] at h
    exact (mem_rim.mp h).2 (by rw [G.flip]; exact Or.inl hx)
  have b : G.rim (s ∪ t) ∪ {p,G.mate p} ⊆ G.rim s ∪ G.rim t := by
    intro q h
    apply mem_union.mpr
    rcases mem_union.mp h with h|h
    · obtain ⟨u,v⟩ := mem_rim.mp h
      exact u.imp (fun r => mem_rim.mpr ⟨r,fun z => v (Or.inl z)⟩)
        (fun r => mem_rim.mpr ⟨r,fun z => v (Or.inr z)⟩)
    rcases mem_insert.mp h with rfl|v
    · exact Or.inl (mem_rim.mpr d)
    rw [mem_singleton.mp v]
    exact Or.inr (mem_rim.mpr e)
  have v := card_le_card b
  rwa [card_union_of_disjoint g,card_pair (Ne.symm d.used),
    card_union_of_disjoint (rim_sep k)] at v

theorem width_separate (k : Disjoint s t) (a : ¬Touches G.Adj s t) :
    G.width (s ∪ t) = G.width s + G.width t := by
  have h : G.rim (s ∪ t) = G.rim s ∪ G.rim t := by
    ext p
    rw [mem_union,mem_rim,mem_rim,mem_rim]
    constructor
    · rintro ⟨u,v⟩
      exact u.imp (fun r => ⟨r,fun z => v (Or.inl z)⟩)
        (fun r => ⟨r,fun z => v (Or.inr z)⟩)
    have q : G.Adj p.1 (G.mate p).1 := ⟨p.2,rfl⟩
    rintro (⟨u,v⟩|⟨u,v⟩)
    · exact ⟨Or.inl u,fun w => w.elim v (fun d => a ⟨_,u,_,d,Or.inr q⟩)⟩
    exact ⟨Or.inr u,fun w => w.elim (fun d => a ⟨_,d,_,u,Or.inr q.symm⟩) v⟩
  unfold width
  rw [h,card_union_of_disjoint (rim_sep k)]

theorem width_split (j : Joined G.Adj s) (a : (s ∩ t).Nonempty) (b : (s ∩ tᶜ).Nonempty) :
    G.width s + 2 ≤ G.width (s ∩ t) + G.width (s ∩ tᶜ) := by
  obtain ⟨x,hx,u⟩ := a
  obtain ⟨y,hy,v⟩ := b
  obtain ⟨z,w,f,k,e,r,d⟩ := j.across (P := (· ∈ t)) hx hy u v
  have eq : (s ∩ t) ∪ (s ∩ tᶜ) = s := by
    ext x
    exact ⟨fun h => h.elim And.left And.left,fun h => (em (x ∈ t)).imp (And.intro h) (And.intro h)⟩
  have h : Disjoint (s ∩ t) (s ∩ tᶜ) := Set.disjoint_left.mpr fun _ a b => b.2 a.2
  simpa only [eq] using width_join (G := G) h ⟨z,⟨w,r⟩,f,⟨k,d⟩,Or.inr e⟩

#print axioms width_split

end
end SCG.Graph
