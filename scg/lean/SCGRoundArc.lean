import SCGRound

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable {m n i j k a' b' : ℕ} {l : ℕ → V}

theorem on_arc (l : ℕ → V) (a : i ≤ k) (b : k ≤ j) : l k ∈ arcSet l i j := ⟨k,a,b,rfl⟩

theorem arc_sub (l : ℕ → V) (a : i ≤ a') (b : b' ≤ j) : arcSet l a' b' ⊆ arcSet l i j := by
  rintro _ ⟨v,d,e,rfl⟩
  exact on_arc l (a.trans d) (e.trans b)

namespace Round

variable (h : G.Round l m n)
include h

theorem separate (p : j < a') (q : b' ≤ n) : Disjoint (arcSet l i j) (arcSet l a' b') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,_,a,rfl⟩ ⟨y,b,c,e⟩
  have := h.unique y x (by omega) (by omega) e
  omega

theorem joined (a : i ≤ j) (b : j ≤ n) : Joined G.Adj (arcSet l i j) := by
  induction j, a using Nat.le_induction with
  | base =>
    have e : arcSet l i i = {l i} := by
      ext x
      constructor
      · rintro ⟨y,r,t,rfl⟩
        exact congrArg l (le_antisymm t r)
      rintro (e : x = l i)
      exact ⟨i,le_rfl,le_rfl,e.symm⟩
    rw [e]
    exact Joined.single _
  | succ j d ih =>
    have e : arcSet l i (j+1) = arcSet l i j ∪ {l (j+1)} := by
      ext x
      constructor
      · rintro ⟨y,r,t,rfl⟩
        rcases t.eq_or_lt with t|t
        · exact Or.inr (congrArg l t)
        exact Or.inl (on_arc _ r (Nat.le_of_lt_succ t))
      rintro (a|a)
      · exact arc_sub _ le_rfl (Nat.le_succ _) a
      exact ⟨_,d.trans (Nat.le_succ _),le_rfl,Eq.symm a⟩
    rw [e]
    exact (ih (by omega)).union (Joined.single _) (fun _ _ => Adj.symm)
      ⟨l j,on_arc _ d le_rfl,_,rfl,Or.inr (h.adj j b)⟩

theorem consecutive (a : i ≤ j) (b : j < k) (c : k ≤ n) :
    Touches G.Adj (arcSet l i j) (arcSet l (j+1) k) :=
  ⟨_,on_arc _ a le_rfl,_,on_arc _ le_rfl b,Or.inr (h.adj _ (by omega))⟩

theorem twice {x} (d : x ∈ arcSet l m n) : G.TwiceIn (arcSet l m n) x := by
  obtain ⟨i,a,b,rfl⟩ := d
  have len := h.len
  have mk (u v : ℕ) (w : m ≤ u) (r : u < v) (s : v ≤ n)
      (f : G.Adj (l i) (l u)) (g : G.Adj (l i) (l v)) : G.TwiceIn (arcSet l m n) (l i) :=
    TwiceIn.neighbors f g (fun e => r.ne (h.unique _ _ (by omega) s e))
      (on_arc _ w (by omega)) (on_arc _ (by omega) s)
  by_cases q : i = m
  · subst i
    exact mk (m+1) n (by omega) (by omega) le_rfl (h.adj m (by omega)) h.back.symm
  have r : G.Adj (l i) (l (i-1)) := by
    have z := (h.adj (i-1) (by omega)).symm
    rwa [Nat.sub_add_cancel (by omega)] at z
  by_cases e : i = n
  · subst i
    exact mk m (n-1) le_rfl (by omega) (by omega) h.back r
  exact mk (i-1) (i+1) (by omega) (by omega) (by omega) r (h.adj _ (by omega))

end Round

end
end SCG.Graph
