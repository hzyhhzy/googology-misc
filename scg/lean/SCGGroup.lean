import SCGIncidence

namespace SCG.Incidence
noncomputable section
open scoped Classical
variable {X Y Z E F H I J : Type}
  {A : Incidence X E} {B : Incidence Y F} {C : Incidence Z H}
  {f : X → Y} {g : Y → Z} {i : I} {j : J}
  {x : X} {y : Y} {p p' : E} {q q' : F}

def restrict (A : Incidence X E) (s : Set X) : Incidence X E where
  node := A.node ∩ s
  wire := {p | ∃ x ∈ A.node ∩ s, A.pin x p}
  pin := A.pin
  active := fun {x _p} h k => ⟨x,h,k⟩

/-- Ports of distinct cells intersect only at wires of the quotient. -/
structure Group (A : Incidence X E) (I : Type) where
  site : X → I
  outer : Set E
  inside : outer ⊆ A.wire
  support : ∀ {p}, p ∈ A.wire → ∃ x ∈ A.node, A.pin x p
  diff : ∀ {x y p}, x ∈ A.node → y ∈ A.node → A.pin x p → A.pin y p →
    site x ≠ site y → p ∈ outer

namespace Group
variable {d : Group A I} {i' : I}

def cell (d : Group A I) (i : I) := A.restrict {x | d.site x = i}

def core (d : Group A I) : Incidence I E where
  node := Set.univ
  wire := d.outer
  pin i p := p ∈ d.outer ∧ p ∈ (d.cell i).wire
  active := fun _ h => h.1

theorem located (d : Group A I) (h : x ∈ A.node) : x ∈ (d.cell (d.site x)).node :=
  ⟨h,rfl⟩

theorem orig (h : p ∈ (d.cell i).wire) : p ∈ A.wire := by
  obtain ⟨x,m,k⟩ := h
  exact A.active m.1 k

theorem overlap (a : p ∈ (d.cell i).wire) (b : p ∈ (d.cell i').wire)
    (e : i ≠ i') : p ∈ d.outer := by
  obtain ⟨x,⟨hx,rfl⟩,u⟩ := a
  obtain ⟨y,⟨hy,rfl⟩,v⟩ := b
  exact d.diff hx hy u v e

theorem belongs (d : Group A I) (h : p ∈ A.wire) : ∃ i, p ∈ (d.cell i).wire := by
  obtain ⟨x,m,k⟩ := d.support h
  exact ⟨_,x,d.located m,k⟩

/-- In a connected piece, the internal wires and any nonempty selection of
the exposed wires form a connected set. -/
def openCell (d : Group A I) (i : I) (U : Set E) :=
  (d.cell i).wire ∩ (U ∪ d.outerᶜ)

def Pass (d : Group A I) :=
  ∀ i U, (∃ p ∈ U, d.core.pin i p) →
    Joined (A.through (d.cell i).node) (d.openCell i U)

/-- Two disjoint groups of at least two ports cannot fit at a given cell. -/
def Narrow (d : Group A I) :=
  ∀ i a b c e, d.core.pin i a → d.core.pin i b → d.core.pin i c → d.core.pin i e →
    a ≠ b → c ≠ e → a = c ∨ a = e ∨ b = c ∨ b = e

end Group

end
end SCG.Incidence
