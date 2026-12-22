import GM.SwingSets

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
theorem Approach.majority (t : Approach G r x A B) (g : Sound G) (s : Sides G r A B)
    (p : Pruned G r A) (u : x ∈ off G r A B)
    (a : t.tip i ∈ A) (b : t.tip j ∈ A) (n : i ≠ j) : both G x r := by
  by_cases f : ∀ l, t.tip l ∈ A
  · obtain ⟨k,F,e⟩ := t.redirect s p u
    obtain ⟨i,j,ki,kj,d⟩ := other k
    exact t.through g s p u (f i) (f j) d e ki kj
  obtain ⟨k,m⟩ := not_forall.mp f
  obtain ⟨F,e⟩ := Approach.landB (t := t) s u ((t.land k).resolve_left m)
  exact t.through g s p u a b n e (by rintro rfl; contradiction) (by rintro rfl; contradiction)

theorem outside (g : Sound G) (s : Sides G r A B) (p : Pruned G r A)
    (q : Pruned G r B) (u : x ∈ off G r A B) : both G x r := by
  obtain ⟨t⟩ := approach s g u
  have b : x ∈ off G r B A := ⟨u.1,fun e => u.2 e.symm⟩
  have l : ∀ i j, i ≠ j → t.tip i ∈ A → t.tip j ∈ A → both G x r :=
    fun _ _ n d e => t.majority g s p u d e n
  have h : ∀ i j, i ≠ j → t.tip i ∈ B → t.tip j ∈ B → both G x r :=
    fun _ _ n d e => t.swap.majority g s.swap q b d e n
  rcases t.land 0 with i|i <;> rcases t.land 1 with j|j
  · exact l 0 1 (by decide) i j
  · rcases t.land 2 with k|k
    · exact l 0 2 (by decide) i k
    exact h 1 2 (by decide) j k
  · rcases t.land 2 with k|k
    · exact l 1 2 (by decide) j k
    exact h 0 2 (by decide) i k
  exact h 0 1 (by decide) i j

def fixed (G : SCG.Graph V) (r : V) := {x | x ≠ r ∧ ¬ both G x r}

theorem at_most_one (g : Sound G) (s : Sides G r A B) (p : Pruned G r A) :
    (fixed G r ∩ A).ncard ≤ 1 :=
  ncard_le_one_iff_subsingleton.mpr (fun _ h _ k => p.unique_middle g h.2 k.2
    (fun d => h.1.2 (p.exchange g s d)) (fun d => k.1.2 (p.exchange g s d)))

/-- Of all non-root vertices at most two can fail to have both
parities of the three disjoint paths. -/
theorem two_centres (g : Sound G) (t : Nonempty (Trip G r)) : (fixed G r).ncard ≤ 2 := by
  obtain ⟨A,B,s,p,q⟩ := pruned g t
  have e : fixed G r ⊆ (fixed G r ∩ A) ∪ (fixed G r ∩ B) := by
    intro x h
    have d : x ∈ deep G r := by
      refine ⟨h.1,?_⟩
      rintro ⟨i,rfl⟩
      exact h.2 (s.first g i)
    have l : x ∈ A ∪ B := by_contradiction fun n => h.2 (outside g s p q ⟨d,n⟩)
    exact l.imp (fun l => ⟨h,l⟩) (fun l => ⟨h,l⟩)
  exact (ncard_le_ncard e).trans ((ncard_union_le ..).trans (Nat.add_le_add
    (at_most_one g s p) (at_most_one g s.swap q)))

#print axioms two_centres

end Cubic

end
end SCG.GMT
