import SCGMass

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {X : Type} {D : Graph X} {a : X → V} {b : X → W} {s : Set X}
  {k : ℕ}

def liftDart (a : X → V) (p : Dart X) : Dart V := (a p.1,p.2)

theorem liftDart_inj (g : Function.Injective a) : Function.Injective (liftDart a) :=
  fun _ _ e => Prod.ext (g (congrArg Prod.fst e)) (congrArg (@Prod.snd V Slot) e)

/-- A common finite part. Its fixed darts are reserved for external links. -/
structure View (D : Graph X) (G : Graph V) (a : X → V) : Prop where
  inj : Function.Injective a
  follow : ∀ p, D.Used p → G.mate (liftDart a p) = liftDart a (D.mate p)

def SingleGap (D : Graph X) (s : Set X) :=
  ({p : Dart X | p.1 ∈ s ∧ ¬D.Used p} : Set (Dart X)).Subsingleton

namespace View
variable (g : View D G a)

include g in
theorem outside {p : Dart V} (h : G.Out (a '' s) p) :
    ∃ q : Dart X, p = liftDart a q ∧ q.1 ∈ s ∧ (D.Used q → D.Out s q) := by
  obtain ⟨x,hx,e⟩ := h.1
  let q := (x,p.2)
  have eq : p = liftDart a q := Prod.ext e.symm rfl
  refine ⟨q,eq,hx,fun u => ⟨hx,?_⟩⟩
  intro m
  apply h.2
  rw [eq,g.follow _ u]
  exact ⟨_,m,rfl⟩

variable [Fintype X]

def boundary (D : Graph X) (a : X → V) (s : Set X) :=
  (D.rim s).image (liftDart a)

include g in
theorem size (s : Set X) : (boundary D a s).card = D.width s :=
  card_image_of_injective _ (liftDart_inj g.inj)

include g in
theorem genuine {p : Dart V} (h : p ∈ boundary D a s) : G.Out (a '' s) p := by
  obtain ⟨q,k,rfl⟩ := mem_image.mp h
  have m := mem_rim.mp k
  refine ⟨⟨_,m.1,rfl⟩,?_⟩
  rw [g.follow _ m.used]
  rintro ⟨x,hx,e⟩
  exact m.2 (g.inj e ▸ hx)

include g in
theorem gap (u : SingleGap D s) {p q : Dart V}
    (l : G.Out (a '' s) p) (r : G.Out (a '' s) q)
    (x : p ∉ boundary D a s) (y : q ∉ boundary D a s) : p = q := by
  obtain ⟨i,rfl,a1,a2⟩ := g.outside l
  obtain ⟨j,rfl,b1,b2⟩ := g.outside r
  have n : ¬D.Used i := fun t => x (mem_image.mpr ⟨i,mem_rim.mpr (a2 t),rfl⟩)
  have m : ¬D.Used j := fun t => y (mem_image.mpr ⟨j,mem_rim.mpr (b2 t),rfl⟩)
  exact congrArg (liftDart a) (u ⟨a1,n⟩ ⟨b1,m⟩)

include g in
theorem width [Fintype V] (u : SingleGap D s) : G.width (a '' s) ≤ D.width s + 1 := by
  have h : (G.rim (a '' s) \ boundary D a s).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact g.gap u (mem_rim.mp (mem_sdiff.mp hp).1) (mem_rim.mp (mem_sdiff.mp hq).1)
      (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).2
  rw [← g.size s]
  have l : G.rim (a '' s) ⊆ boundary D a s ∪ (G.rim (a '' s) \ boundary D a s) := by
    intro p m
    by_cases k : p ∈ boundary D a s
    · exact mem_union_left _ k
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,k⟩)
  exact (card_le_card l).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

#print axioms width
end View

end
end SCG.Graph
