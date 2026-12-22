import GM.VertexCut

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
def block (G : SCG.Graph V) (A : Set V) (w : V) :=
  {x ∈ A | ∀ {u v D}, Gate G A u v D → (x ∈ D ↔ w ∈ D)}

section
omit [Fintype V]

theorem member (h : w ∈ A) : w ∈ block G A w := ⟨h,fun _ => Iff.rfl⟩

theorem same (a : x ∈ block G A w) (b : y ∈ block G A w)
    (e : Gate G A v z D) : x ∈ D ↔ y ∈ D := (a.2 e).trans (b.2 e).symm

theorem after_gate (e : Gate G A x y D) (a : x ∈ block G A w) :
    Disjoint D (block G A w) :=
  disjoint_left.mpr fun _ k m => e.src.2 ((same m a e).mp k)

theorem get_gate (a : x ∈ block G A w) (b : y ∈ A) (d : G.Adj x y)
    (c : y ∉ block G A w) : ∃ D, Gate G A x y D := by
  by_contra! n
  apply c
  refine ⟨b,?_⟩
  intro u v D e
  rw [← a.2 e]
  constructor
  · intro t
    by_contra l
    obtain ⟨rfl,rfl⟩ := e.cross _ ⟨a.1,l⟩ _ t d
    exact n D e
  intro t
  by_contra l
  obtain ⟨rfl,rfl⟩ := e.cross _ ⟨b,l⟩ _ t d.symm
  exact n _ e.swap

theorem gate_unique (j : Joined G.Adj A)
    (e : Gate G A x y D) (f : Gate G A v z E)
    (a : x ∈ block G A w) (b : v ∈ block G A w)
    (l : r ∈ D) (k : r ∈ E) : x = v ∧ y = z := by
  have s := f.close (e.side j) e.sub
    (disjoint_right.mp (after_gate e a) b) l k
  exact f.cross x ⟨a.1,disjoint_right.mp (after_gate f b) a⟩ y (s e.dst) e.adj

end

theorem block_locked (p : Pruned G r A) (g : Sound G) (n : (block G A w).Nontrivial)
    (m : x ∈ block G A w) (b : y ∈ deep G r) (d : G.Adj x y) : y ∈ A := by
  by_contra k
  obtain ⟨z,u,f⟩ := n.exists_ne x
  let D := cluster G.Adj (A \ {x}) z
  have h : z ∈ D := cluster_self ⟨u.1,f⟩
  exact p.locks g (branch u.1 f) m.1
    (fun _ e => e.src.2 ((same u m e).mp h)) ⟨b,k⟩ d

#print axioms block_locked

end Cubic

end
end SCG.GMT
