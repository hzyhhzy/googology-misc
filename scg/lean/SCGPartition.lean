import SCGNumber

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}

open Incidence
variable {σ : V → I} {i j : I}

def zoneOf (s : Set V) (σ : V → I) (i : I) := s ∩ {x | σ x = i}

def group (G : Graph V) (s : Set V) (σ : V → I) : Group (G.circuit s) I where
  site := σ
  outer := {e | ∃ i, e ∈ G.border (zoneOf s σ i)}
  inside := by
    rintro _ ⟨i,h⟩
    obtain ⟨x,m,u⟩ := border_wire h
    exact ⟨x,m.1,u⟩
  support h := h
  diff := by
    intro x y e hx hy a b ne
    exact ⟨σ x,border_iff.mpr ⟨⟨x,⟨hx,rfl⟩,a⟩,⟨y,fun k => ne k.2.symm,b⟩⟩⟩

theorem cell_circuit : (G.group s σ).cell i = G.circuit (zoneOf s σ i) := rfl

theorem pin_iff : (G.group s σ).core.pin i e ↔ e ∈ G.border (zoneOf s σ i) := by
  constructor
  · rintro ⟨⟨j,h⟩,k⟩
    by_cases d : i = j
    · exact d.symm ▸ h
    obtain ⟨x,m,u⟩ := border_wire h
    exact border_iff.mpr ⟨k,⟨x,fun w => d (w.2.symm.trans m.2),u⟩⟩
  intro h
  exact ⟨⟨i,h⟩,border_wire h⟩

theorem exterior (a : e ∈ G.border s) : e ∈ (G.group s σ).outer := by
  obtain ⟨p,h,rfl⟩ := a
  exact ⟨σ p.1,p,⟨⟨h.1,rfl⟩,fun m => h.2 m.1⟩,rfl⟩

theorem internal (a : p.1 ∈ zoneOf s σ i) (b : (G.mate p).1 ∈ zoneOf s σ i) :
    G.line p ∉ (G.group s σ).outer := by
  rintro ⟨j,q,k,d⟩
  rcases line_eq d with rfl|rfl
  · exact k.2 ((a.2.symm.trans k.1.2) ▸ b)
  exact k.2 (by rw [G.flip]; exact (b.2.symm.trans k.1.2) ▸ a)

theorem group_narrow [Fintype V] (l : ∀ i, G.width (zoneOf s σ i) ≤ 3) :
    (G.group s σ).Narrow := by
  intro i a b c d u v w z
  exact (G.numbered _).four (l i) (pin_iff.mp u) (pin_iff.mp v) (pin_iff.mp w) (pin_iff.mp z)

theorem group_pass (l : ∀ i, Joined G.Adj (zoneOf s σ i)) : (G.group s σ).Pass := by
  rintro i U ⟨p,h,k⟩
  refine ⟨⟨p,k.2,Or.inl h⟩,?_⟩
  intro P step a ha u b hb
  obtain ⟨x,hx,v⟩ := ha.1
  obtain ⟨y,hy,w⟩ := hb.1
  let Q := fun x : V => ∀ e ∈ (G.group s σ).openCell i U, G.Incident x e → P e
  have start : Q x := fun _ m t => step _ ha _ m ⟨x,hx,v,t⟩ u
  suffices Q y from this _ hb w
  refine (l i).go Q ?_ _ hx start _ hy
  rintro z hz t ht ⟨j,rfl⟩ r
  by_cases l : G.Used (z,j)
  · have m : G.line (z,j) ∈ (G.group s σ).openCell i U :=
      ⟨⟨z,hz,l.incident⟩,Or.inr (internal hz ht)⟩
    exact fun _ a b => step _ m _ a ⟨_,ht,l.other,b⟩ (r _ m l.incident)
  have m : G.mate (z,j) = (z,j) := not_not.mp l
  rw [m]
  exact r

#print axioms group_pass

end
end SCG.Graph
