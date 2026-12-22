import SCGDoubleExit

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable {m n : ℕ} {l : ℕ → V}

/-- A closed interval in a simple path, with its endpoints connected. -/
structure Round (G : Graph V) (l : ℕ → V) (m n : ℕ) : Prop where
  len : m+2 ≤ n
  unique : ∀ i j, i ≤ n → j ≤ n → l i = l j → i = j
  adj : ∀ i, i < n → G.Adj (l i) (l (i+1))
  back : G.Adj (l n) (l m)

def arcSet (l : ℕ → V) (a b : ℕ) := {x | ∃ i, a ≤ i ∧ i ≤ b ∧ l i = x}

theorem Simple.avoid (h : G.Simple) (f : G.Full) (x y z : V) :
    ∃ w, G.Adj x w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra! a
  let g := fun i : Slot => (G.mate (x,i)).1
  have u (i j : Slot) (d : i ≠ j) : g i ≠ g j :=
    fun k => d (h.noParallel x _ _ (f.used _) (f.used _) k)
  have v (i : Slot) : g i = y ∨ g i = z := by
    by_cases b : g i = y
    · exact Or.inl b
    exact Or.inr (a (g i) ⟨i,rfl⟩ (f _) b)
  rcases v 0 with e|e <;> rcases v 1 with k|k <;> rcases v 2 with t|t <;>
    first | exact u 0 1 (by decide) (e.trans k.symm)
          | exact u 0 2 (by decide) (e.trans t.symm)
          | exact u 1 2 (by decide) (k.trans t.symm)

theorem extend_loop [Fintype V] {n : ℕ} {l : ℕ → V} (h : G.Simple) (f : G.Full)
    (d : ∀ i ≤ n, l i ≠ x)
    (u : ∀ i j, i ≤ n → j ≤ n → l i = l j → i = j)
    (a : ∀ i, i < n → G.Adj (l i) (l (i+1))) :
    ∃ l m n, G.Round l m n ∧ x ∉ arcSet l m n := by
  obtain ⟨y,r,g,c,e⟩ := h.avoid f (l n) x (l (n-1))
  by_cases p : y ∈ arcSet l 0 n
  · obtain ⟨m,_,k,t⟩ := p
    have k' : m ≠ n := fun q => g (t.symm.trans (congrArg l q))
    have k'' : m ≠ n-1 := fun q => e (t.symm.trans (congrArg l q))
    refine ⟨l,m,n,⟨by omega,u,a,t.symm ▸ r⟩,?_⟩
    rintro ⟨i,_,v,w⟩
    exact d i v w
  let w := fun i => if i ≤ n then l i else y
  have dw (i) (_k : i ≤ n+1) : w i ≠ x := by
    unfold w
    split
    · exact d _ ‹_›
    exact c
  have uw (i j) (k : i ≤ n+1) (v : j ≤ n+1) (e : w i = w j) : i = j := by
    unfold w at e
    split at e <;> split at e
    · exact u i j ‹_› ‹_› e
    · exact (p ⟨i,Nat.zero_le _,‹_›,e⟩).elim
    · exact (p ⟨j,Nat.zero_le _,‹_›,e.symm⟩).elim
    omega
  have aw (i) (k : i < n+1) : G.Adj (w i) (w (i+1)) := by
    rcases (Nat.le_of_lt_succ k).eq_or_lt with q|q
    · subst i; simpa [w] using r
    simp only [w,if_pos q.le,if_pos (show i+1 ≤ n from q)]
    exact a i q
  exact extend_loop (n := n+1) (l := w) h f dw uw aw
termination_by Fintype.card V - n
decreasing_by
  have b := Fintype.card_le_of_injective (fun i : Fin (n+1) => l i.val)
    (fun i j e => Fin.ext (u i j (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e))
  rw [Fintype.card_fin] at b
  omega

theorem cycle_away [Fintype V] (h : G.Simple) (f : G.Full) (x : V) :
    ∃ l m n, G.Round l m n ∧ x ∉ arcSet l m n :=
  extend_loop (n := 0) (l := fun _ => (G.mate (x,0)).1) h f (fun _ _ => f (x,0))
    (fun _ _ i j _ => by omega) (fun _ k => (Nat.not_lt_zero _ k).elim)

#print axioms cycle_away

end
end SCG.Graph
