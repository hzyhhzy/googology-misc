import SCGFlow

/-! Edge Menger in unit flow form, with a prescribed value up to the cut bound. -/
namespace SCG.Graph
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {p q : Dart V} {x y z : V} {k : ℕ}

namespace Flow
variable (a : Flow G)

def Sends (x y : V) (k : ℕ) : Prop :=
  ∀ v, a.div v = (if v = x then (k : ℤ) else 0) - (if v = y then (k : ℤ) else 0)

variable [Fintype V]

theorem sum_inside_zero (s : Set V) :
    ∑ q, (if q.1 ∈ s ∧ (G.mate q).1 ∈ s then a.u q else 0) = 0 := by
  let u (q : Dart V) := if q.1 ∈ s ∧ (G.mate q).1 ∈ s then a.u q else 0
  have h : (∑ q, u q) = -∑ q, u q := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Function.Involutive.toPerm G.mate G.flip)
    intro q
    change u q = -u (G.mate q)
    simp [u, a.flip,and_comm]
    split <;> simp
  change ∑ q, u q = 0
  omega

theorem flux (s : Set V) :
    ∑ q ∈ G.rim s, a.u q = ∑ v, (if v ∈ s then a.div v else 0) := by
  conv_lhs => rw [← add_zero (∑ _q ∈ G.rim s, a.u _q), ← a.sum_inside_zero s,rim,sum_filter,
    ← sum_add_distrib,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  by_cases h : v ∈ s
  · rw [if_pos h,div]
    apply sum_congr rfl
    intro i _
    by_cases k : (G.mate (v,i)).1 ∈ s <;> simp [Out,h,k]
  · simp [Out,h]

omit [Fintype V] in
theorem sum_cap (t : Finset (Dart V)) : ∑ r ∈ t, a.u r ≤ (t.card : ℤ) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert r t hr ih =>
    rw [sum_insert hr,card_insert_of_notMem hr]
    have := a.cap r
    omega

variable {a}
theorem Sends.across (g : a.Sends x y k) {s : Set V} (hx : x ∈ s) (hy : y ∉ s) :
    ∑ q ∈ G.rim s, a.u q = (k : ℤ) := by
  rw [flux]
  rw [sum_eq_single x]
  · have ne : x ≠ y := fun e => hy (e ▸ hx)
    simp [hx,g x,ne]
  · intro z _ ne
    by_cases p : z = y
    · simp [p,hy]
    simp [g z,p,ne]
  · simp

theorem Sends.tight (g : a.Sends x y k) {s : Set V} (hx : x ∈ s) (hy : y ∉ s)
    (h : G.width s ≤ k) {q} (hq : G.Out s q) : a.u q = 1 := by
  by_contra ne
  have m := mem_rim.mpr hq
  have pos : 0 < (G.rim s).card := card_pos.mpr ⟨q,m⟩
  have c := a.sum_cap ((G.rim s).erase q)
  have t := sum_erase_add (G.rim s) a.u m
  have u := a.cap q
  rw [g.across hx hy] at t
  rw [card_erase_of_mem m] at c
  unfold width at h
  omega

theorem Sends.raise (g : a.Sends x y k) (h : ∀ s : Set V, x ∈ s → y ∉ s → k < G.width s) :
    ∃ b : Flow G, b.Sends x y (k+1) := by
  have into : y ∈ a.Basin x := by
    by_contra miss
    have full : (∑ q ∈ G.rim (a.Basin x), a.u q) =
        ∑ _q ∈ G.rim (a.Basin x), (1 : ℤ) :=
      sum_congr rfl (fun _ u => a.saturated (mem_rim.mp u))
    rw [g.across (a.self_mem _) miss] at full
    have eq : k = G.width (a.Basin x) := by
      have u : (k : ℤ) = (G.rim (a.Basin x)).card := by simpa using full
      unfold width
      omega
    exact (h _ (a.self_mem _) miss).ne eq
  obtain ⟨_,reach⟩ := into
  obtain ⟨b,u,_⟩ := a.augment reach
  refine ⟨b,?_⟩
  intro v
  rw [u,g v]
  by_cases hx : v = x <;> by_cases hy : v = y <;> unfold bit <;> split_ifs <;> omega

end Flow

theorem send [Fintype V] (h : ∀ s : Set V, x ∈ s → y ∉ s → k ≤ G.width s) :
    ∃ a : Flow G, a.Sends x y k := by
  induction k with
  | zero => exact ⟨Flow.zero G,fun v => by simp⟩
  | succ k ih =>
    obtain ⟨a,g⟩ := ih (fun s l r => (h _ l r).trans' (Nat.le_succ k))
    exact g.raise h

theorem Linked.send [Fintype V] (h : G.Linked k) (x y : V) :
    ∃ a : Flow G, a.Sends x y k :=
  Graph.send (fun _ hx hy => h.side hx hy)

#print axioms Linked.send
#print axioms Flow.Sends.tight
end
end SCG.Graph
