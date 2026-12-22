import GM.PlaneOrTripod
import GM.LegMove

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Wagner

def bundle (x : V) (f : Slot → List V) := {y | ∃ i, y ∈ x :: f i}

omit [Fintype V] in
theorem bundle_join {f : Slot → List V} (h : ∀ i, (x :: f i).IsChain G.Adj) :
    Joined G.Adj (bundle x f) := by
  refine ⟨⟨x,0,List.mem_cons_self⟩,?_⟩
  rintro P step y ⟨i,u⟩ p z ⟨j,k⟩
  have go (i : Slot) := (list_join (h i)).go P
    (fun _ a _ b => step _ ⟨i,a⟩ _ ⟨i,b⟩)
  exact go j _ List.mem_cons_self (go i _ u p _ List.mem_cons_self) _ k

omit [Fintype V] in
theorem bundle_info {s : Slot → V} {f : Slot → List V}
    (e : ∀ i, (x :: f i ++ [s i]).IsChain G.Adj) :
    Joined G.Adj (bundle x f) ∧ ∀ i, near G (s i) (bundle x f) :=
  ⟨bundle_join fun i => (List.isChain_append.mp (e i)).1,
    fun i => (beforeLast (e i)).mono fun _ h => ⟨i,h⟩⟩

theorem of_theta (g : Sound G) (t : Theta (simple g)) : Nonempty (Trip G t.z) := by
  let l := fun i => (t.post i).reverse
  have u := bundle_info (x := t.u) (f := t.pre) (s := t.s) (G := G)
    (fun i => (t.pathList 0 i).2.1)
  have w := bundle_info (x := t.v) (f := l) (s := t.s) (G := G)
    (fun i => (t.pathList 1 i).2.1)
  have m {i : Slot} {x} (h : x ∈ t.u :: t.pre i) : x ∈ t.L 0 i ∧ x ≠ t.s i := by
    have d : ((t.u :: t.pre i) ++ [t.s i]).Nodup := (t.pathList 0 i).1
    exact ⟨List.mem_append_left [t.s i] h,(List.nodup_append.mp d).2.2 x h _
      List.mem_cons_self⟩
  have n {i : Slot} {x} (h : x ∈ t.v :: l i) : x ∈ t.L 1 i ∧ x ≠ t.s i := by
    have d : ((t.v :: l i) ++ [t.s i]).Nodup := (t.pathList 1 i).1
    exact ⟨List.mem_append_left [t.s i] h,(List.nodup_append.mp d).2.2 x h _
      List.mem_cons_self⟩
  refine ⟨⟨t.s,t.m,_,_,fun i => (t.hC i).2,fun i => (t.hC i).1,?_,u.1,w.1,?_,?_,?_,u.2,w.2⟩⟩
  · intro i j d x a b
    have c : x = t.z := t.disj22 d (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b)
    exact (List.nodup_cons.mp (t.hC i).1).1 (c ▸ a)
  · apply disjoint_left.mpr
    rintro x ⟨i,a⟩ ⟨j,b⟩
    exact (m a).2 (t.disj01 (m a).1 (n b).1).2
  · rintro i x p ⟨j,a⟩
    exact (m a).2 (t.disjP2 (j' := i) (t.L0_inP (m a).1) p).2
  rintro i x p ⟨j,a⟩
  exact (n a).2 (t.disjP2 (j' := i) (t.L1_inP (n a).1) p).2

theorem alternative (g : Sound G) (r : V) : plane g ∨ Nonempty (Trip G r) := by
  rcases split g r with p|⟨t,rfl⟩
  · exact Or.inl p
  exact Or.inr (of_theta g t)

#print axioms alternative

end Cubic

end
end SCG.GMT
