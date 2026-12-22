import GM.RootLegs

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
namespace Trip
variable {T : Trip G r}

omit [Fintype V] in
theorem shorten (T : Trip G r) (e : v ∈ T.m i) (h : near G v T.A) :
    ∃ T' : Trip G r, T'.cost < T.cost := by
  obtain ⟨l,t,m⟩ := List.append_of_mem e
  let d := t ++ [T.s i]
  let C := carrier d
  have n : d ≠ [] := by simp [d]
  have tip : T.s i ∈ C := by simp [C,carrier,d]
  have k : r :: T.strip i = (r :: l ++ [v]) ++ d := by
    simp [strip,m,d]
  have o : r :: T.strip i = (r :: l) ++ v :: d := by simp [strip,m,d]
  have w : (r :: T.strip i).IsChain G.Adj := T.walk i
  have z : (r :: T.strip i).Nodup := T.nd i
  have u := w
  rw [o] at u
  have f := (List.isChain_append.mp u).2.1
  have p : near G v C := afterFirst f n
  have j : Joined G.Adj C := list_join' (List.isChain_cons.mp f).2 n
  rw [k] at w z
  have w' := (List.isChain_append.mp w).1
  have z' := List.nodup_append.mp z
  let s' := Function.update T.s i v
  let m' := Function.update T.m i l
  let q := fun a => m' a ++ [s' a]
  have at₀ : q i = l ++ [v] := by simp [q,m',s']
  have rest : ∀ a, a ≠ i → q a = T.strip a :=
    fun a b => by simp [q,m',s',strip,b]
  have e' : T.strip i = (l ++ [v]) ++ d := (List.cons.inj k).2
  have sub : ∀ a, q a ⊆ T.strip a := by
    intro a
    by_cases b : a = i
    · subst a
      rw [at₀,e']
      exact List.subset_append_left _ _
    rw [rest _ b]
  have inC : ∀ x ∈ C, x ∈ T.strip i :=
    fun x b => e'.symm ▸ List.mem_append_right _ b
  have same : ∀ a, ∀ x ∈ r :: q a, x ∈ r :: T.strip a := by
    intro a x b
    exact List.mem_cons.mpr ((List.mem_cons.mp b).imp_right (fun y => sub a y))
  have right : Joined G.Adj (T.B ∪ C) := by
    obtain ⟨b,y,d⟩ := T.hitB i
    exact T.right.union j sym ⟨_,y,_,tip,Or.inr d.symm⟩
  let T' : Trip G r := {
    s := s'
    m := m'
    A := T.A
    B := T.B ∪ C
    walk := by
      intro a
      change (r :: q a).IsChain G.Adj
      by_cases b : a = i
      · subst a
        rw [at₀]
        exact w'
      rw [rest _ b]
      exact T.walk a
    nd := by
      intro a
      change (r :: q a).Nodup
      by_cases b : a = i
      · subst a
        rw [at₀]
        exact z'.1
      rw [rest _ b]
      exact T.nd a
    apart a b k _ y h := T.apart _ _ k _ (sub a y) (sub b h)
    left := T.left
    right := right
    diff := disjoint_union_right.mpr ⟨T.diff,disjoint_left.mpr
      (fun _ a b => T.clearA i _ (List.mem_cons_of_mem _ (inC _ b)) a)⟩
    clearA a _ b := T.clearA _ _ (same a _ b)
    clearB := by
      intro a x b g
      rcases g with g|g
      · exact T.clearB _ _ (same a _ b) g
      change x ∈ r :: q a at b
      by_cases u : a = i
      · subst a
        rw [at₀] at b
        exact z'.2.2 x b x g rfl
      have v := inC _ g
      rcases List.mem_cons.mp b with rfl|y
      · exact T.out _ v
      exact T.apart _ _ u _ (sub a y) v
    hitA := by
      intro a
      by_cases b : a = i
      · simpa [s',b] using h
      simpa [s',b] using T.hitA a
    hitB := by
      intro a
      by_cases b : a = i
      · simpa [s',b] using p.mono (subset_union_right (s := T.B))
      simpa [s',b] using (T.hitB a).mono (subset_union_left (t := C))
  }
  refine ⟨T',Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,?_⟩⟩
  · intro a _
    change (m' a).length ≤ (T.m a).length
    by_cases b : a = i
    · subst a
      simp [m',m]
    simp [m',b]
  change (m' i).length < (T.m i).length
  simp [m',m]

#print axioms shorten

end Trip

end Cubic

end
end SCG.GMT
