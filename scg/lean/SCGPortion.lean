import SCGWire
import SCGCluster
import SCGExclude

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}

def Closed (G : Graph V) (s : Set V) := ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s

theorem cluster_closed (x : V) : G.Closed (cluster G.Adj Set.univ x) :=
  fun _ h _ e => cluster_add (fun _ _ => Adj.symm) h e trivial

namespace Closed

variable (c : G.Closed s)

def restrict (c : G.Closed s) : Graph s where
  mate p := (⟨(G.mate (p.1.val,p.2)).1,c _ p.1.property _ ⟨p.2,rfl⟩⟩,
    (G.mate (p.1.val,p.2)).2)
  flip := by
    rintro ⟨⟨x,h⟩,i⟩
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (G.flip (x,i))
    exact congrArg (fun p : Dart V => p.2) (G.flip (x,i))

theorem dir {x y : s} : c.restrict.Adj x y ↔ G.Adj x.val y.val := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i,congrArg Subtype.val e⟩
  rintro ⟨i,e⟩
  exact ⟨i,Subtype.ext e⟩

theorem used {v : s} {i : Slot} (u : c.restrict.Used (v,i)) : G.Used (v.val,i) := by
  intro h
  exact u (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Dart V => p.2) h))

theorem simple (a : G.Simple) : c.restrict.Simple := by
  constructor
  · rintro ⟨v,i⟩ e h
    exact a.noLoop _ (c.used e) (congrArg Subtype.val h)
  · intro v i j u k h
    exact a.noParallel _ _ _ (c.used u) (c.used k) (congrArg Subtype.val h)

end Closed

structure Piece (G : Graph V) (s : Set V) where
  n : ℕ
  graph : Graph (Fin n)
  name : s ≃ Fin n
  adj : ∀ x y : s, graph.Adj (name x) (name y) ↔ G.Adj x.val y.val
  simple : graph.Simple

namespace Piece
variable (L : Piece G s)

def make [Fintype s] (a : G.Simple) (c : G.Closed s) : Piece G s where
  n := Fintype.card s
  graph := c.restrict.rename (Fintype.equivFin s)
  name := Fintype.equivFin s
  adj := by
    intro x y
    rw [← c.dir]
    have aux (i : Slot) : ((c.restrict.rename (Fintype.equivFin s)).mate
        ((Fintype.equivFin s) x,i)).1 = (Fintype.equivFin s) (c.restrict.mate (x,i)).1 := by
      simp [rename,darts]
    simp only [Adj,aux,Equiv.apply_eq_iff_eq]
  simple := (c.simple a).rename _

def back (i : Fin L.n) : V := (L.name.symm i).val

theorem adj_iff (i j : Fin L.n) : L.graph.Adj i j ↔ G.Adj (L.back i) (L.back j) := by
  simpa only [back,Equiv.apply_symm_apply] using L.adj (L.name.symm i) (L.name.symm j)

theorem joined (h : Joined G.Adj s) : Joined L.graph.Adj Set.univ := by
  obtain ⟨x,d⟩ := h.some
  refine ⟨⟨L.name ⟨x,d⟩,trivial⟩,?_⟩
  intro P k i _ a j _
  let Q := fun x : V => ∀ v : x ∈ s, P (L.name ⟨x,v⟩)
  have b : Q (L.back i) := by intro u; simpa [back] using a
  have q := h.go Q (fun x m y n r w _ =>
    k _ trivial _ trivial ((L.adj _ _).mpr r) (w m)) _ (L.name.symm i).property b
      _ (L.name.symm j).property (L.name.symm j).property
  simpa using q

def into : Minor L.graph.Adj G.Adj :=
  singletonMinor _ L.back (Subtype.val_injective.comp L.name.symm.injective)
    (fun _ _ e => Or.inr ((L.adj_iff _ _).mp e))

end Piece

end
end SCG.Graph
