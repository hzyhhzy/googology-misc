import GM.CubicFork

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
namespace Link
variable {L : Slot → Set V} {d e : Dart V} {α : Type} {F : Dart V → α}
  {l : Link G v r σ L} {m : α}

structure Edges (G : SCG.Graph V) (F : Dart V → α) : Prop where
  same : ∀ {d e}, F d = F e ↔ d = e ∨ d = G.mate e

def allowed (_l : Link G v r σ L) (i : Slot) (d : Dart V) :=
  d = (v,i) ∨ d = (r,σ i) ∨ d.1 ∈ L i

def used (l : Link G v r σ L) (i : Slot) (d : Dart V) :=
  l.allowed i d ∧ l.allowed i (G.mate d)

def wires (l : Link G v r σ L) (F : Dart V → α) (i : Slot) :=
  F '' {d | l.used i d}

section
omit [Fintype V]

theorem Edges.flip (w : Edges G F) (d) : F (G.mate d) = F d := w.same.mpr (Or.inr rfl)

theorem reverse (h : l.used i d) : l.used i (G.mate d) :=
  ⟨h.2,by rw [G.flip];exact h.1⟩

theorem test (l : Link G v r σ L) (w : Edges G F) :
    F d ∈ l.wires F i ↔ l.used i d := by
  constructor
  · rintro ⟨e,h,k⟩
    rcases w.same.mp k with rfl|rfl
    · exact h
    have q := reverse (show l.used i (G.mate d) from h)
    rwa [G.flip] at q
  exact fun h => ⟨_,h,rfl⟩

theorem allowed_src (l : Link G v r σ L) (n : v ≠ r)
    (u : l.allowed i (v,j)) : j = i := by
  rcases u with a|a|a
  · exact congrArg Prod.snd a
  · exact (n (congrArg Prod.fst a)).elim
  exact ((l.each i).source a).elim

theorem allowed_dst (l : Link G v r σ L) (n : v ≠ r)
    (u : l.allowed i (r,j)) : j = σ i := by
  rcases u with a|a|a
  · exact (n (congrArg Prod.fst a).symm).elim
  · exact congrArg Prod.snd a
  exact ((l.each i).target a).elim

theorem unique (l : Link G v r σ L) (n : v ≠ r)
    (u : l.allowed i d) (w : l.allowed j d) : i = j := by
  rcases u with rfl|rfl|k
  · exact l.allowed_src n w
  · exact σ.injective (l.allowed_dst n w)
  rcases w with rfl|rfl|a
  · exact ((l.each i).source k).elim
  · exact ((l.each i).target k).elim
  exact by_contradiction fun e => disjoint_left.mp (l.sep e) k a

theorem apart (l : Link G v r σ L) (n : v ≠ r) (w : Edges G F)
    (a : m ∈ l.wires F i) (b : m ∈ l.wires F j) : i = j := by
  obtain ⟨d,h,rfl⟩ := a
  exact l.unique n h.1 ((l.test w).mp b).1

end

theorem direct (l : Link G v r σ L) (g : Sound G) (i : Slot) (a : N G v i = r) :
    G.mate (v,i) = (r,σ i) := by
  have k := (l.each i).route.resolve_right fun h => (l.each i).target (a ▸ h.1)
  refine g.eq_dart a ?_
  rw [G.flip]
  exact k.2.1.symm

theorem ends (l : Link G v r σ L) (g : Sound G) (i : Slot) :
    l.used i (v,i) ∧ l.used i (r,σ i) := by
  rcases (l.each i).route with ⟨u,b⟩|⟨c,d,_⟩
  · have a := l.direct g i u
    have p : l.used i (v,i) := ⟨Or.inl rfl,Or.inr (Or.inl a)⟩
    exact ⟨p,a ▸ reverse p⟩
  exact ⟨⟨Or.inl rfl,Or.inr (Or.inr c)⟩,⟨Or.inr (Or.inl rfl),Or.inr (Or.inr d)⟩⟩

#print axioms ends

end Link

end Cubic

end
end SCG.GMT
