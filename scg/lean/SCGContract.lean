import SCGConnected
import SCGSubdivision

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Routing
variable [Fintype V] [Fintype W] (r : Routing G H f)

def route (p : Dir G) := (r.trace p).choose

/-- Each internal vertex of a path goes to the endpoint of lower index. -/
def turf (v : V) : Set W := {w | w = f v ∨ ∃ p : Dir G, p.src = v ∧
    Fintype.equivFin V p.src < Fintype.equivFin V p.rev.src ∧
    ∃ i, i ≤ (r.route p).d ∧ ((r.route p).edge i).1 = w}

theorem home (v : V) : f v ∈ r.turf v := Or.inl rfl

theorem turf_branch {v x : V} (h : f x ∈ r.turf v) : x = v := by
  rcases h with e|⟨p,rfl,_,i,t,u⟩
  · exact r.inj e
  rcases i with _|i
  · exact r.inj (u.symm.trans (r.route p).start)
  exact ((r.route p).away _ t (Nat.succ_pos _) ⟨x,u.symm⟩).elim

theorem turf_apart {u v : V} {w : W} (h : w ∈ r.turf u) (k : w ∈ r.turf v) : u = v := by
  by_cases b : w ∈ Set.range f
  · obtain ⟨x,rfl⟩ := b
    exact (r.turf_branch h).symm.trans (r.turf_branch k)
  rcases h with rfl|⟨p,rfl,l,i,h,rfl⟩
  · exact (b ⟨_,rfl⟩).elim
  rcases k with e|⟨q,rfl,t,j,k,e⟩
  · exact (b ⟨_,e.symm⟩).elim
  have x := (r.trace p).choose_spec _ ⟨i,h,rfl⟩
  have y := (r.trace q).choose_spec _ ⟨j,k,rfl⟩
  rcases r.vertex x y e.symm b with same|opp
  · exact congrArg Dir.src (Subtype.ext same : p = q)
  obtain rfl : p.rev = q := Subtype.ext opp
  rw [Dir.rev_rev] at t
  exact (not_lt.mpr l.le t).elim

theorem turf_propagate {v : V} (P : W → Prop)
    (step : ∀ x ∈ r.turf v, ∀ y ∈ r.turf v, H.Adj x y → P x → P y)
    (base : P (f v)) : ∀ y ∈ r.turf v, P y := by
  rintro _ (rfl|⟨p,rfl,l,i,t,rfl⟩)
  · exact base
  have mem (j : ℕ) (hj : j ≤ (r.route p).d) : ((r.route p).edge j).1 ∈ r.turf p.src :=
    Or.inr ⟨_,rfl,l,_,hj,rfl⟩
  induction i with
  | zero => rwa [(r.route p).start]
  | succ i ih =>
    exact step _ (mem _ (Nat.le_of_succ_le t)) _ (mem _ t)
      ⟨_,(r.route p).chain _ t⟩ (ih (Nat.le_of_succ_le t))

theorem turf_joined (v : V) : Joined H.Adj (r.turf v) := by
  refine ⟨⟨_,r.home v⟩,?_⟩
  intro P step x hx h
  apply r.turf_propagate P step
  by_contra no
  exact r.turf_propagate (fun y => ¬P y)
    (fun i a j b e g u => g (step _ b _ a e.symm u)) no _ hx h

theorem turf_edge {u v : V} (h : G.Adj u v) (l : Fintype.equivFin V u < Fintype.equivFin V v) :
    Touches H.Adj (r.turf u) (r.turf v) := by
  obtain ⟨i,rfl⟩ := h
  have g : G.Used (u,i) := fun e => (ne_of_lt l) (by rw [e])
  let p : Dir G := ⟨_,g⟩
  let w := r.route p
  refine ⟨(w.edge w.d).1,Or.inr ⟨p,rfl,l,w.d,le_rfl,rfl⟩,_,r.home _,Or.inr ?_⟩
  exact ⟨(w.edge w.d).2,w.stop⟩

def contract : Minor G.Adj H.Adj where
  part := r.turf
  connected := r.turf_joined
  apart := r.turf_apart
  edge := by
    intro u v h
    rcases lt_trichotomy (Fintype.equivFin V u) (Fintype.equivFin V v) with l|l|l
    · exact r.turf_edge h l
    · obtain rfl := (Fintype.equivFin V).injective l
      exact Touches.meet (r.home _) (r.home _)
    exact (r.turf_edge h.symm l).symm (fun _ _ g => g.symm)

theorem covers {I : Type} {R : I → I → Prop} {m : Minor R G.Adj} {v : V} {i : I}
    (h : v ∈ m.part i) : f v ∈ (m.comp r.contract).part i :=
  ⟨v,h,r.home _⟩

#print axioms contract
end Routing

end
end SCG.Graph
