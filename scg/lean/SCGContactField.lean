import SCGContacts

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
namespace Density

variable {V : Type} {G : Graph V} {p q r s : Finset (Set V)}
  {a b c u v : Set V} {x y : V} {i j k : ℕ}

/-- A family of disjoint connected parts. -/
structure Field (G : Graph V) (s : Finset (Set V)) : Prop where
  conn : ∀ {a}, a ∈ s → Joined G.Adj a
  sep : ∀ {a b x}, a ∈ s → b ∈ s → x ∈ a → x ∈ b → a = b

theorem Field.sub (f : Field G s) (l : r ⊆ s) : Field G r :=
  ⟨fun h => f.conn (l h),fun h k => f.sep (l h) (l k)⟩

theorem Field.push (f : Field G r) (m : Joined G.Adj a)
    (l : ∀ {b x}, b ∈ r → x ∈ a → x ∈ b → False) :
    Field G (insert a r) := by
  refine ⟨?_,?_⟩
  · intro b h
    rcases mem_insert.mp h with rfl|p
    · exact m
    exact f.conn p
  intro c b x h k u v
  rcases mem_insert.mp h with rfl|p <;> rcases mem_insert.mp k with rfl|q
  · rfl
  · exact (l q u v).elim
  · exact (l p v u).elim
  exact f.sep p q u v

theorem Field.contract (f : Field G (insert a (insert b r))) (ha : a ∉ r) (hb : b ∉ r)
    (t : Touches G.Adj a b) :
    Field G (insert (a ∪ b) r) ∧ a ∪ b ∉ r := by
  have na : a ∈ insert a (insert b r) := mem_insert_self ..
  have nb : b ∈ insert a (insert b r) := mem_insert_of_mem (mem_insert_self ..)
  have sub : r ⊆ insert a (insert b r) := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have d : ∀ {c x}, c ∈ r → x ∈ a ∪ b → x ∈ c → False := by
    intro c x h k u
    rcases k with k|k
    · exact ha ((f.sep (sub h) na u k) ▸ h)
    exact hb ((f.sep (sub h) nb u k) ▸ h)
  have conn := (f.conn na).union (f.conn nb) (fun _ _ h => h.symm) t
  obtain ⟨x,hx⟩ := conn.some
  exact ⟨(f.sub sub).push conn d,fun h => d h hx hx⟩

def Built (s : Finset (Set V)) (u : Set V) :=
  ∀ ⦃x⦄, x ∈ u → ∃ a ∈ s, x ∈ a ∧ a ⊆ u

/-- k universal parts and at least three other parts. For k=3
they give the two sides of a K_{3,3} minor. -/
def Found (G : Graph V) (s : Finset (Set V)) (k : ℕ) :=
  ∃ p r : Finset (Set V), r.card = k ∧ r ⊆ p ∧ k+3 ≤ p.card ∧ Field G p ∧
    (∀ a ∈ p, Built s a) ∧ (∀ a ∈ r, ∀ b ∈ p, Touches G.Adj a b)

theorem Found.rebase (h : Found G p k) (e : ∀ a ∈ p, Built s a) : Found G s k := by
  obtain ⟨b,r,z,l,i,f,g,w⟩ := h
  refine ⟨b,r,z,l,i,f,?_,w⟩
  intro t m x u
  obtain ⟨v,d,xv,l⟩ := g _ m u
  obtain ⟨a,y,xa,s⟩ := e _ d xv
  exact ⟨a,y,xa,s.trans l⟩

theorem Found.expand (h : Found G (insert (a ∪ b) r) k) :
    Found G (insert a (insert b r)) k := by
  apply h.rebase
  intro c m x t
  rcases mem_insert.mp m with rfl|l
  · rcases t with t|t
    · exact ⟨a,by simp,t,Set.subset_union_left⟩
    exact ⟨b,by simp,t,Set.subset_union_right⟩
  exact ⟨c,by simp [l],t,Set.Subset.refl _⟩

theorem Found.apex (f : Field G (insert a r)) (no : a ∉ r)
    (h : Found G (nbr G r a) k) : Found G (insert a r) (k+1) := by
  obtain ⟨p,u,l,z,i,g,b,t⟩ := h
  have ma : a ∈ insert a r := mem_insert_self ..
  have d : ∀ {u x}, u ∈ p → x ∈ a → x ∈ u → False := by
    intro u x m e w
    obtain ⟨c,z,y,_⟩ := b u m w
    have r := (mem.mp z).1
    exact no ((f.sep (mem_insert_of_mem r) ma y e) ▸ r)
  have q (u : Set V) (m : u ∈ p) : Touches G.Adj a u := by
    obtain ⟨x,hx⟩ := (g.conn m).some
    obtain ⟨c,z,_,s⟩ := b u m hx
    exact (mem.mp z).2.mono (Set.Subset.refl _) s
  have c := f.conn ma
  obtain ⟨x,v⟩ := c.some
  have am : a ∉ p := fun h => d h v v
  have an : a ∉ u := fun h => am (z h)
  refine ⟨insert a p,insert a u,by rw [card_insert_of_notMem an,l],
    insert_subset_insert a z,by rw [card_insert_of_notMem am]; omega,g.push c d,?_,?_⟩
  · intro u h x n
    rcases mem_insert.mp h with rfl|h
    · exact ⟨_,ma,n,Set.Subset.refl _⟩
    obtain ⟨w,r,y,z⟩ := b u h n
    exact ⟨w,mem_insert_of_mem (mem.mp r).1,y,z⟩
  intro u h v y
  rcases mem_insert.mp h with rfl|m <;> rcases mem_insert.mp y with rfl|e
  · exact self c
  · exact q _ e
  · exact flip (q _ (z m))
  exact t u m v e

#print axioms Found.apex

end Density
end
end SCG.Graph
