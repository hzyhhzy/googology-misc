import SCGLeadWire

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
open Incidence
variable [Fintype V]

namespace RimLift

variable (L : G.RimLift t s)

def wire (e : Set (Dart V)) :=
  if h : e ∈ G.border t then L.c.path (L.next ⟨e,h⟩).val
  else {d | e ∈ (G.circuit t).wire ∧ d = e}

theorem self (h : e ∈ (G.circuit t).wire) : e ∈ L.wire e := by
  unfold wire
  split
  next u =>
    obtain ⟨p,a,rfl⟩ := u
    exact ⟨p,L.hit p a,rfl⟩
  next => exact ⟨h,rfl⟩

theorem lives (h : d ∈ L.wire e) :
    e ∈ (G.circuit t).wire ∧ d ∈ (G.circuit s).wire := by
  unfold wire at h
  split at h
  next u => exact ⟨border_wire u,Corridor.path_live h⟩
  next =>
    obtain ⟨w,rfl⟩ := h
    obtain ⟨x,k,p⟩ := w
    exact ⟨⟨x,k,p⟩,x,L.c.sub k,p⟩

theorem apart (h : d ∈ L.wire e) (k : d ∈ L.wire a) : e = a := by
  unfold wire at h k
  split at h <;> split at k
  · exact congrArg Subtype.val (L.next.injective (Subtype.ext (Corridor.path_uniq h k)))
  · next _ w =>
      obtain ⟨b,rfl⟩ := k
      exact (w (Corridor.path_hit h b)).elim
  · next w _ =>
      obtain ⟨b,rfl⟩ := h
      exact (w (Corridor.path_hit k b)).elim
  · exact h.2.symm.trans k.2

def model : Model (G.circuit t) (G.circuit s) id where
  point := fun h => L.c.sub h
  inj := Set.injOn_id _
  net := L.wire
  lives h := L.lives h
  apart := fun h k => L.apart h k
  joined := by
    intro e h
    unfold wire
    split
    next k => exact L.c.path_join (mem_rim.mp (L.next ⟨e,k⟩).property)
    next =>
      simp only [h,true_and]
      exact Joined.single _
  atPin h k := ⟨_,L.self ⟨_,h,k⟩,k⟩

theorem fits (n : G.Number s) : (L.down n).Fits n := by
  refine ⟨L.equal,id,L.model,?_⟩
  intro e d u v k
  have p : n.port (L.matchPort ⟨e,u⟩).val = n.port d := by
    simpa only [down,dif_pos u] using k
  have m := n.inj (L.matchPort ⟨e,u⟩).property v p
  change d ∈ L.wire e
  rw [wire,dif_pos u]
  exact ⟨_,.out (mem_rim.mp (L.next ⟨e,u⟩).property),m⟩

end RimLift

/-- Every numbering on the outer boundary pulls back along disjoint paths. -/
theorem Interval.number (h : G.Interval (G.width s) t s) (b : t ⊆ s)
    (e : G.width t = G.width s) (n : G.Number s) : ∃ m : G.Number t, m.Fits n := by
  obtain ⟨L⟩ := h.lift b e
  exact ⟨L.down n,L.fits n⟩

#print axioms Interval.number

end
end SCG.Graph
