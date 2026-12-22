import SCGGrammar
import SCGLabel

namespace SCG.Graph
noncomputable section
open Pattern
open scoped Classical
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X}
/-- Each legal arm has one child. The kit bounds the number of arms. -/
structure Scheme (D : Kit X) where
  edge : A → ℕ → A → Prop
  rank : A → ℕ
  less : ∀ {a k b}, edge a k b → rank b < rank a
  port : ∀ {a k b}, edge a k b → D.openAt a k
  func : ∀ {a k b c}, edge a k b → edge a k c → b = c

namespace Scheme
variable {T : Scheme D} {a b c d : A} {k l : ℕ} {s t : Pattern A}
abbrev Arm (T : Scheme D) (a : A) := {k // ∃ b, T.edge a k b}
def target (T : Scheme D) (a : A) (e : T.Arm a) := e.property.choose

theorem link (T : Scheme D) (a : A) (e : T.Arm a) : T.edge a e.val (T.target a e) :=
  e.property.choose_spec

instance (T : Scheme D) (a : A) : Fintype (T.Arm a) :=
  let f := fun p : T.Arm a => D.pin a p.val
  letI := Finite.of_injective f (fun i j e => Subtype.ext
    (D.distinguish a _ _ (T.port (T.link a i)) (T.port (T.link a j)) e))
  Fintype.ofFinite _

def Follows (T : Scheme D) (s : Pattern A) :=
  ∀ i k j, s.Child i k j → T.edge (s.label i) k (s.label j)

def Gives (T : Scheme D) (s : Pattern A) (i : s.Pos) (k : ℕ) :=
  ∀ b, T.edge (s.label i) k b → ∃ j, s.Child i k j ∧ s.label j = b

structure Chart (T : Scheme D) (a : A) (s : Pattern A) : Prop where
  head : s.head = a
  good : Good D s
  follows : T.Follows s
  gives : ∀ i k, T.Gives s i k

structure Partial (T : Scheme D) (a : A) (u : Finset (T.Arm a)) (s : Pattern A) : Prop where
  head : s.head = a
  good : Good D s
  follows : T.Follows s
  gives : ∀ i k, i ≠ s.root ∨ s.UsedAt k → T.Gives s i k
  used : ∀ k, s.UsedAt k ↔ ∃ e ∈ u, e.val = k

theorem Partial.atom (T : Scheme D) (a : A) : T.Partial a ∅ (.atom a) := by
  refine ⟨rfl,trivial,fun _ _ _ h => (show False from h).elim,?_,by simp⟩
  rintro i k (e|u)
  · exact (e rfl).elim
  exact (used_atom _ u).elim

theorem Partial.add {u : Finset (T.Arm a)} {e : T.Arm a}
    (f : T.Partial a u s) (fresh : e ∉ u) (g : T.Chart (T.target a e) t) :
    T.Partial a (insert e u) (s.add e.val t) := by
  have h : T.edge s.head e.val t.head := by rw [f.head,g.head]; exact T.link a e
  refine ⟨f.head,⟨f.good,g.good,T.port h,?_⟩,?_,?_,?_⟩
  · intro m
    obtain ⟨z,o,l⟩ := (f.used _).mp m
    exact fresh (Subtype.ext l ▸ o)
  · rintro (i|i) k (j|j) m
    · exact f.follows i k j m
    · obtain ⟨rfl,rfl,rfl⟩ := m
      exact h
    · exact (show False from m).elim
    exact g.follows i k j m
  · rintro (i|i) k r b w
    · by_cases m : i = s.root ∧ k = e.val
      · obtain ⟨rfl,rfl⟩ := m
        exact ⟨Sum.inr t.root,⟨rfl,rfl,rfl⟩,T.func h w⟩
      have z : i ≠ s.root ∨ s.UsedAt k := by
        by_cases v : i = s.root
        · subst i
          exact Or.inr ((r.resolve_left (not_not.mpr rfl)).resolve_left (fun p => m ⟨rfl,p⟩))
        exact Or.inl v
      obtain ⟨j,c,l⟩ := f.gives i k z b w
      exact ⟨Sum.inl j,c,l⟩
    obtain ⟨j,c,l⟩ := g.gives i k b w
    exact ⟨Sum.inr j,c,l⟩
  intro k
  simp [f.used,eq_comm]

theorem Partial.complete (f : T.Partial a Finset.univ s) : T.Chart a s := by
  refine ⟨f.head,f.good,f.follows,?_⟩
  intro i k b w
  apply f.gives i k _ b w
  by_cases g : i = s.root
  · subst i
    change T.edge s.head k b at w
    rw [f.head] at w
    exact Or.inr ((f.used k).mpr ⟨⟨k,b,w⟩,Finset.mem_univ _,rfl⟩)
  exact Or.inl g

theorem assemble (T : Scheme D) (a : A) : ∃ s, T.Chart a s := by
  have parts (e : T.Arm a) : ∃ t, T.Chart (T.target a e) t := T.assemble _
  suffices c : ∀ u, ∃ s, T.Partial a u s by
    obtain ⟨s,h⟩ := c Finset.univ
    exact ⟨s,h.complete⟩
  intro u
  induction u using Finset.induction_on with
  | empty => exact ⟨_,Partial.atom ..⟩
  | @insert e u h ih =>
    obtain ⟨s,f⟩ := ih
    obtain ⟨t,g⟩ := parts e
    exact ⟨_,f.add h g⟩
termination_by T.rank a
decreasing_by exact T.less (T.link a e)

def tree (T : Scheme D) (a : A) := (T.assemble a).choose
theorem chart (T : Scheme D) (a : A) : T.Chart a (T.tree a) := (T.assemble a).choose_spec

#print axioms chart

end Scheme
end
end SCG.Graph
