import SCGPanel

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
namespace Panel
variable {T : Type} [Size n] {P : Panel n T} {a : Site n ⊕ T → V} {b : Bool} {x : T}
def lane (P : Panel n T) (a : Site n ⊕ T → V) (x : T) : Set V :=
  {a (.inr x)} ∪ ((a ∘ Sum.inl) '' {p | p.1.2 = P.pos x})

omit [Size n] in
theorem lane_tip (P : Panel n T) (a : Site n ⊕ T → V) (x : T) : a (.inr x) ∈ P.lane a x :=
  Or.inl rfl

omit [Size n] in
theorem lane_sub (P : Panel n T) (a : Site n ⊕ T → V) (x : T) : P.lane a x ⊆ Set.range a := by
  rintro w (h|⟨y,_,rfl⟩)
  · exact ⟨_,(show w = a _ from h).symm⟩
  exact ⟨_,rfl⟩

theorem lane_link (h : View P.graph G a) (x : T) : Joined G.Adj (P.lane a x) := by
  have e : G.Adj (a (.inr x)) (a (.inl (P.foot x false))) :=
    ⟨0,congrArg Prod.fst (incident h x false)⟩
  exact (Joined.single _).union ((mesh h).cols (P.pos x)) (fun _ _ => Adj.symm)
    ⟨_,rfl,_,⟨P.foot x false,rfl,rfl⟩,Or.inr e⟩

theorem lane_apart (h : View P.graph G a) {x y : T} {v : V}
    (l : v ∈ P.lane a x) (r : v ∈ P.lane a y) : x = y := by
  rcases l with e|⟨p,k,rfl⟩ <;> rcases r with t|⟨q,u,eq⟩
  · exact Sum.inr.inj (h.inj ((show _ = a _ from e).symm.trans t))
  · cases h.inj (show a (.inl q) = a (.inr x) from eq.trans e)
  · cases h.inj (show a (.inl p) = a (.inr y) from t)
  obtain rfl : q = p := Sum.inl.inj (h.inj eq)
  exact P.inj ((show q.1.2 = _ from k).symm.trans u)

omit [Size n] in
theorem lane_many (P : Panel n T) (a : Site n ⊕ T → V) (x : T) :
    n ≤ mass ((a ∘ Sum.inl) ⁻¹' P.lane a x) := by
  refine (Fintype.card_fin n).symm.le.trans ?_
  apply mass.lift (fun i => ((i,P.pos x),(0:Corner)))
  · exact fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).1).1
  exact fun i => Or.inr ⟨((i,P.pos x),0),rfl,rfl⟩

variable {U : Type} {m r t k : ℕ} [Size m] {Q : Panel m U} {c : Site m ⊕ U → V}

def cable (h : View P.graph G a) (g : View Q.graph G c)
    (d : Disjoint (Set.range a) (Set.range c)) (l : Fin k ↪ T) (u : Fin k ↪ U)
    (edge : ∀ i, G.Adj (a (.inr (l i))) (c (.inr (u i))))
    (lr : r < n) (lt : t < m) : G.Cable (a ∘ Sum.inl) (c ∘ Sum.inl) k r t where
  part i := P.lane a (l i) ∪ Q.lane c (u i)
  link i := (lane_link h _).union (lane_link g _) (fun _ _ => Adj.symm)
    ⟨_,P.lane_tip _ _,_,Q.lane_tip _ _,Or.inr (edge i)⟩
  apart := by
    rintro i j v (x|x) (y|y)
    · exact l.injective (lane_apart h x y)
    · exact (Set.disjoint_left.mp d (P.lane_sub _ _ x) (Q.lane_sub _ _ y)).elim
    · exact (Set.disjoint_left.mp d (P.lane_sub _ _ y) (Q.lane_sub _ _ x)).elim
    exact u.injective (lane_apart g x y)
  left i := lt_of_lt_of_le lr ((P.lane_many a (l i)).trans (mass.mono (fun _ z => Or.inl z)))
  right i := lt_of_lt_of_le lt ((Q.lane_many c (u i)).trans (mass.mono (fun _ z => Or.inr z)))

#print axioms cable

end Panel

end Cylinder

end
end SCG.Graph
