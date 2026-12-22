import GM.TreeExit

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
def off (G : SCG.Graph V) (r : V) (A B : Set V) := deep G r \ (A ∪ B)

def ready (G : SCG.Graph V) (x : V) (C : Set V) :=
  C = ∅ ∨ Joined G.Adj C ∧ near G x C

def stops (G : SCG.Graph V) (x : V) (C : Set V) (t : V) :=
  G.Adj x t ∨ near G t C

structure Approach (G : SCG.Graph V) (r x : V) (A B : Set V) where
  limb : Slot → Set V
  tip : Slot → V
  distinct : Function.Injective tip
  land : ∀ i, tip i ∈ A ∪ B
  sep : Pairwise (fun i j => Disjoint (limb i) (limb j))
  inside : ∀ i, limb i ⊆ off G r A B
  start : ∀ i, x ∉ limb i
  good : ∀ i, ready G x (limb i)
  touch : ∀ i, stops G x (limb i) (tip i)

section
omit [Fintype V]

theorem ready.finish (u : ready G x U) (h : stops G x U y)
    (k : y ∈ D) (c : Joined G.Adj D) :
    ∃ E, D ⊆ E ∧ E ⊆ D ∪ U ∧ Joined G.Adj E ∧ near G x E := by
  rcases h with h|⟨b,t,f⟩
  · exact ⟨_,Subset.rfl,subset_union_left,c,y,k,h⟩
  obtain ⟨l,m⟩ := u.resolve_left (nonempty_iff_ne_empty.mp ⟨b,t⟩)
  exact ⟨D ∪ U,subset_union_left,Subset.rfl,
    c.union l sym ⟨_,k,_,t,Or.inr f⟩,m.mono subset_union_right⟩

def Approach.swap (t : Approach G r x A B) : Approach G r x B A where
  limb := t.limb
  tip := t.tip
  distinct := t.distinct
  land i := (t.land i).symm
  sep := t.sep
  inside _ _ h := ⟨(t.inside _ h).1,fun k => (t.inside _ h).2 k.symm⟩
  start := t.start
  good := t.good
  touch := t.touch

end

theorem step_in (s : Sides G r A B) (g : Sound G) (u : x ∈ off G r A B)
    (a : G.Adj x y) : y ∈ deep G r := by
  refine ⟨fun e => u.1.2 (e ▸ a.symm),?_⟩
  rintro ⟨i,rfl⟩
  exact u.2 ((s.tip g i a.symm).resolve_left u.1.1)

theorem land_arm (s : Sides G r A B) (g : Sound G) (u : x ∈ off G r A B)
    (l : Arm G x r (N G x i) (N G r j) U) :
    ∃ C t, t ∈ U ∧ t ∈ A ∪ B ∧ C ⊆ U ∧ C ⊆ off G r A B ∧ ready G x C ∧ stops G x C t := by
  have o := step_in s g u (adj G x i)
  have h := l.first o.1
  by_cases a : N G x i ∈ A ∪ B
  · exact ⟨∅,_,h,a,empty_subset _,empty_subset _,Or.inl rfl,Or.inl (adj _ _ _)⟩
  have j' := l.last (fun e => u.1.2 (e ▸ adj _ _ _))
  have q : N G x i ∈ U ∩ off G r A B := ⟨h,o,a⟩
  have d : N G r j ∉ off G r A B := fun f => f.1.2 (adj _ _ _)
  obtain ⟨z,w,t,k,n,e⟩ := (l.join ⟨_,h⟩).exit sym q j' d
  have b := cluster_sub _ _ _ w
  have y := step_in s g b.2 e
  exact ⟨_,_,k,by_contradiction fun m => n ⟨y,m⟩,
    (cluster_sub ..).trans inter_subset_left,(cluster_sub ..).trans inter_subset_right,
    Or.inr ⟨joined_cluster q,_,cluster_self q,adj _ _ _⟩,Or.inr ⟨_,w,e.symm⟩⟩

theorem approach (s : Sides G r A B) (g : Sound G) (u : x ∈ off G r A B) :
    Nonempty (Approach G r x A B) := by
  obtain ⟨σ,L,h⟩ := g.paths u.1.1
  choose C t a b c d e f using fun i => land_arm s g u (h.each i)
  have inj : Function.Injective t := fun i j k =>
    by_contradiction fun l => disjoint_left.mp (h.sep l) (a i) (k.symm ▸ a j)
  exact ⟨⟨C,t,inj,b,fun _ _ m => (h.sep m).mono (c _) (c _),d,
    fun i z => (h.each i).source (c i z),e,f⟩⟩

#print axioms approach

end Cubic

end
end SCG.GMT
