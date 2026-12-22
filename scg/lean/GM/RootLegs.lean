import GM.Swing

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
def carrier (l : List V) := {x | x ∈ l}

section
omit [Fintype V]
variable {l m : List V}

theorem list_join (h : (x::l).IsChain G.Adj) : Joined G.Adj (carrier (x::l)) := by
  induction l generalizing x with
  | nil =>
    rw [show carrier [x] = {x} by ext; simp [carrier]]
    exact Joined.single x
  | cons y l ih =>
    have u := List.isChain_cons.mp h
    have n : near G x (carrier (y::l)) := ⟨y,List.mem_cons_self,u.1 y rfl⟩
    rw [show carrier (x::y::l) = insert x (carrier (y::l)) by ext; simp [carrier]]
    exact n.insert (ih u.2)

theorem list_join' (h : l.IsChain G.Adj) (w : l ≠ []) : Joined G.Adj (carrier l) := by
  cases l with
  | nil => contradiction
  | cons => exact list_join h

theorem beforeLast (h : ((x::l) ++ [y]).IsChain G.Adj) :
    near G y (carrier (x::l)) := by
  have n : x :: l ≠ [] := List.cons_ne_nil _ _
  exact ⟨_,List.getLast_mem n,((List.isChain_append.mp h).2.2 _
    (List.getLast?_eq_some_getLast n) y rfl).symm⟩

theorem afterFirst (h : (x::l).IsChain G.Adj) (n : l ≠ []) :
    near G x (carrier l) :=
  ⟨_,List.head_mem n,(List.isChain_cons.mp h).1 _ (List.head?_eq_some_head n)⟩

end

/-- The three paths leave the root and reach three distinct tips.
Beyond the tips only two disjoint connected sets are retained. -/
structure Trip (G : SCG.Graph V) (r : V) where
  s : Slot → V
  m : Slot → List V
  A : Set V
  B : Set V
  walk : ∀ i, (r :: m i ++ [s i]).IsChain G.Adj
  nd : ∀ i, (r :: m i ++ [s i]).Nodup
  apart : ∀ i j, i ≠ j → ∀ x ∈ m i ++ [s i], x ∉ m j ++ [s j]
  left : Joined G.Adj A
  right : Joined G.Adj B
  diff : Disjoint A B
  clearA : ∀ i, ∀ x ∈ r :: m i ++ [s i], x ∉ A
  clearB : ∀ i, ∀ x ∈ r :: m i ++ [s i], x ∉ B
  hitA : ∀ i, near G (s i) A
  hitB : ∀ i, near G (s i) B

namespace Trip
variable (T : Trip G r)

def strip (i : Slot) := T.m i ++ [T.s i]

def cost := ∑ i : Slot, (T.m i).length

def swap : Trip G r where
  s := T.s
  m := T.m
  A := T.B
  B := T.A
  walk := T.walk
  nd := T.nd
  apart := T.apart
  left := T.right
  right := T.left
  diff := T.diff.symm
  clearA := T.clearB
  clearB := T.clearA
  hitA := T.hitB
  hitB := T.hitA

omit [Fintype V] in
theorem tip (i : Slot) : T.s i ∈ T.strip i := by simp [strip]

omit [Fintype V] in
theorem inj : Function.Injective T.s := by
  intro i j e
  by_contra n
  exact T.apart _ _ n _ (T.tip i) (e.symm ▸ T.tip j)

omit [Fintype V] in
theorem out (i : Slot) : r ∉ T.strip i := (List.nodup_cons.mp (T.nd i)).1

omit [Fintype V] in
theorem initial (i : Slot) : near G r (carrier (T.strip i)) :=
  afterFirst (x := r) (l := T.strip i) (T.walk i) (by simp [strip])

#print axioms Trip.initial
end Trip

end Cubic

end
end SCG.GMT
