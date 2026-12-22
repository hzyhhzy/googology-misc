import SCGLeg

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W}
  {s : Set V} {x y z : V} {n m : ℕ} {p q r : Dart V}

def travel (G : Graph V) (s : Set V) (u : Slot → Dart V) (x : V) :=
  G.lengthIn s x (u 0).1 + G.lengthIn s x (u 1).1 + G.lengthIn s x (u 2).1

/-- A 1-median of at most three terminals, padded to three with arbitrary vertices.
Any shortest paths from this vertex to the terminals meet only at the centre. -/
structure Fork (G : Graph V) (s : Set V) (u : Slot → Dart V) where
  centre : V
  at_centre : centre ∈ s
  connected : Joined G.Adj s
  terminals : ∀ i, (u i).1 ∈ s
  best : ∀ x ∈ s, G.travel s u centre ≤ G.travel s u x
  leg : ∀ i, Leg G s centre (u i)

variable {u : Slot → Dart V} {i j : Slot}

theorem fork_exists (c : Joined G.Adj s) (t : ∀ i, (u i).1 ∈ s) :
    Nonempty (Fork G s u) := by
  have e : ∃ n, ∃ x ∈ s, G.travel s u x = n := by
    obtain ⟨x,hx⟩ := c.some
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,a⟩ := Nat.find_spec e
  exact ⟨⟨x,hx,c,t,fun y hy => a.trans_le (Nat.find_min' e ⟨y,hy,rfl⟩),
    fun i => Classical.choice (leg_exists c hx (t i))⟩⟩

private theorem twice_drop (f g : Slot → ℕ) (d : ℕ) (a : 0 < d)
    (b : f 0 + f 1 + f 2 ≤ g 0 + g 1 + g 2) (c : ∀ i, g i ≤ d + f i)
    (h : d + g i ≤ f i) (k : d + g j ≤ f j) : i = j := by
  have l := c 0
  have m := c 1
  have n := c 2
  rcases slot_cases i with rfl|rfl|rfl <;>
    rcases slot_cases j with rfl|rfl|rfl <;> first | rfl | omega

theorem Fork.meet (a : Fork G s u) (h : (a.leg i).Has p) (k : (a.leg j).Has q)
    (e : p.1 = q.1) (d : p.1 ≠ a.centre) : i = j := by
  have r := h.steps.symm
  have b := k.sum_le
  rw [← e] at b
  exact twice_drop (fun i => G.lengthIn s a.centre (u i).1)
    (fun i => G.lengthIn s p.1 (u i).1) _ (h.steps.pos (Ne.symm d)) (a.best p.1 h.stay)
    (fun i => (r.trans (shortest a.connected a.at_centre (a.terminals i))).le) h.sum_le b

#print axioms Fork.meet

end
end SCG.Graph
