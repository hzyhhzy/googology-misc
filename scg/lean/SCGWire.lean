import SCGGluing
import SCGFinite

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}

/-- A physical wire remembers its two darts. -/
def line (G : Graph V) (p : Dart V) : Set (Dart V) := {p,G.mate p}

@[simp] theorem line_flip (G : Graph V) (p : Dart V) : G.line (G.mate p) = G.line p := by
  ext q
  simp [line,or_comm]

theorem line_eq (a : G.line p = G.line q) : p = q ∨ p = G.mate q := by
  have h : p ∈ G.line q := a ▸ (show p ∈ G.line p by simp [line])
  exact h

def Incident (G : Graph V) (x : V) (e : Set (Dart V)) :=
  ∃ p, p.1 = x ∧ G.Used p ∧ G.line p = e

theorem Used.incident (a : G.Used p) : G.Incident p.1 (G.line p) := ⟨p,rfl,a,rfl⟩

theorem Used.other (a : G.Used p) : G.Incident (G.mate p).1 (G.line p) :=
  ⟨_,rfl,(G.used_mate _).mpr a,G.line_flip _⟩

theorem Incident.at_line (a : G.Incident x (G.line p)) : x = p.1 ∨ x = (G.mate p).1 := by
  obtain ⟨q,rfl,_,d⟩ := a
  exact (line_eq d).imp (congrArg Prod.fst) (congrArg Prod.fst)

theorem Incident.close (a : G.Incident x e) (c : G.Incident y e) : Close G.Adj x y := by
  obtain ⟨p,rfl,_,rfl⟩ := a
  rcases c.at_line with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr ⟨p.2,rfl⟩

theorem Incident.four (h₁ : G.Incident x e) (h₂ : G.Incident x d)
    (h₃ : G.Incident x a) {l : Set (Dart V)} (h₄ : G.Incident x l) (ed : e ≠ d) (al : a ≠ l) :
    e = a ∨ e = l ∨ d = a ∨ d = l := by
  obtain ⟨⟨u,i⟩,rfl,_,rfl⟩ := h₁
  obtain ⟨⟨v,j⟩,rfl,_,rfl⟩ := h₂
  obtain ⟨⟨w,k⟩,rfl,_,rfl⟩ := h₃
  obtain ⟨⟨z,m⟩,rfl,_,rfl⟩ := h₄
  by_contra! n
  have h := Routing.collide i j k m (by rintro rfl; exact n.2.1 rfl)
    (by rintro rfl; exact n.2.2.1 rfl) (by rintro rfl; exact n.1 rfl)
    (by rintro rfl; exact n.2.2.2 rfl) (by rintro rfl; exact al rfl)
  exact ed (h ▸ rfl)

def circuit (G : Graph V) (s : Set V) : Incidence V (Set (Dart V)) where
  node := s
  wire := {e | ∃ x ∈ s, G.Incident x e}
  pin := G.Incident
  active := fun {x _} h u => ⟨x,h,u⟩

def border (G : Graph V) (s : Set V) := {e | ∃ p, G.Out s p ∧ G.line p = e}

theorem Out.in_border (h : G.Out s p) : G.line p ∈ G.border s := ⟨_,h,rfl⟩

theorem Out.unique (h : G.Out s p) (k : G.Out s q) (d : G.line p = G.line q) : p = q := by
  rcases line_eq d with e|rfl
  · exact e
  exact (k.2 h.1).elim

theorem border_wire (h : e ∈ G.border s) : e ∈ (G.circuit s).wire := by
  obtain ⟨p,k,rfl⟩ := h
  exact ⟨_,k.1,k.used.incident⟩

@[simp] theorem border_compl (G : Graph V) (s : Set V) : G.border sᶜ = G.border s := by
  have u {s : Set V} {p : Dart V} (d : G.Out s p) : G.Out sᶜ (G.mate p) :=
    ⟨d.2,by simpa using d.1⟩
  ext e
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨_,by simpa only [compl_compl] using u h,line_flip _ _⟩
  rintro ⟨p,h,rfl⟩
  exact ⟨_,u h,line_flip _ _⟩

theorem border_iff : e ∈ G.border s ↔ e ∈ (G.circuit s).wire ∧ e ∈ (G.circuit sᶜ).wire := by
  constructor
  · intro h
    exact ⟨border_wire h,border_wire (by rwa [border_compl])⟩
  rintro ⟨⟨x,u,⟨p,rfl,l,rfl⟩⟩,⟨y,v,w⟩⟩
  rcases Incident.at_line w with rfl|rfl
  · exact (v u).elim
  exact ⟨p,⟨u,v⟩,rfl⟩

end
end SCG.Graph
