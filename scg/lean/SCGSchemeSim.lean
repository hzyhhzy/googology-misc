import SCGSchemePath

namespace SCG.Graph
noncomputable section
open Pattern
open scoped Classical
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X}
namespace Scheme
variable {T : Scheme D} {a b c d : A} {k l : ℕ} {s t : Pattern A}
def Apart (T : Scheme D) :=
  ∀ ⦃a k b⦄, T.edge a k b → ∀ c, (D.part a).Top (D.part c) → ¬(D.part b).Top (D.part c)

def Safe (D : Kit X) (a : A) :=
  ∀ b (f : X a → X b), Routing (D.part a) (D.part b) f →
    ∀ k, D.openAt a k → f (D.pin a k) ≠ D.up b

/-- A simulation may pass over intermediate target nodes, but the
chosen path must start at the image of the source child's socket. -/
def Sim (T : Scheme D) (S : A → A → Prop) :=
  ∀ ⦃a b⦄, S a b → ∃ f : X a → X b, Nonempty (Routing (D.part a) (D.part b) f) ∧
    ∀ ⦃k c⦄, T.edge a k c → ∃ l d e, T.edge b l d ∧ T.Path d e ∧
      f (D.pin a k) = D.pin b l ∧ S c e

variable {p : s.Pos → t.Pos}

def Straight (D : Kit X) (s t : Pattern A) (p : s.Pos → t.Pos) (i : s.Pos) :=
  ∀ f, Aligned D s t p i f → ∀ k, D.openAt (s.label i) k →
    f (D.pin (s.label i) k) ≠ D.up (t.label (p i))

theorem Apart.ne (u : T.Apart) (f : T.Follows s) (h : Match D s t p)
    {i j : s.Pos} (e : s.Child i k j) : p i ≠ p j := by
  intro m
  have y := h.top j
  rw [← m] at y
  exact u (f _ _ _ e) _ (h.top i) y

theorem Apart.direction (u : T.Apart) (f : T.Follows s) (h : Match D s t p)
    {i j : s.Pos} (e : s.Child i k j) (x : Straight D s t p i) :
    ∃ l, t.dir (p i) (p j) = some l := by
  obtain ⟨φ,m⟩ := h i
  have d := m.child k j e (u.ne f h e)
  cases k' : t.dir (p i) (p j) with
  | none =>
    rw [k'] at d
    exact (x φ m k (T.port (f _ _ _ e)) d).elim
  | some l => exact ⟨_,rfl⟩

theorem Apart.straight (u : T.Apart) (f : T.Follows s) (h : Match D s t p)
    (w : Safe D s.head) : ∀ i, Straight D s t p i := by
  apply all_from_root
  · exact fun g z => w _ _ z.route.some
  intro i k j m r g y l a v
  obtain ⟨q,e⟩ := u.direction f h m r
  have d := y.parent i k m (u.ne f h m).symm
  rw [reverse_none e] at d
  exact D.separate _ _ a (y.route.some.inj (v.trans d.symm))

def Rel (s t : Pattern A) (p : s.Pos → t.Pos) (a b : A) :=
  ∃ i, s.label i = a ∧ t.label (p i) = b

theorem Apart.sim (u : T.Apart) (f : T.Chart a s) (g : T.Follows t)
    (h : Match D s t p) (w : Safe D a) : T.Sim (Rel s t p) := by
  rw [← f.head] at w
  rintro x y ⟨i,rfl,rfl⟩
  obtain ⟨φ,z⟩ := h i
  refine ⟨φ,z.route,?_⟩
  intro k b m
  obtain ⟨j,l,rfl⟩ := f.gives i k b m
  obtain ⟨r,e⟩ := u.direction f.follows h l (u.straight f.follows h w i)
  obtain ⟨c,d,a⟩ := g.walk e
  have x := z.child k j l (u.ne f.follows h l)
  rw [e] at x
  exact ⟨r,c,_,d,a,x,j,rfl,rfl⟩

variable {S P : A → A → Prop}
theorem Sim.top (h : T.Sim S) (l : S a b) : (D.part a).Top (D.part b) :=
  (h l).imp fun _ v => v.1

theorem model (u : T.Apart) (w : Safe D a)
    {p : (T.tree a).Pos → (T.tree b).Pos} (h : Match D (T.tree a) (T.tree b) p)
    (e : ∀ i, P ((T.tree a).label i) ((T.tree b).label (p i))) :
    ∃ S, T.Sim S ∧ (∀ ⦃x y⦄, S x y → P x y) ∧ ∃ y, T.Path b y ∧ S a y := by
  refine ⟨_,u.sim (T.chart a) (T.chart b).follows h w,?_,_,
    T.at_tree b (p (T.tree a).root),_,(T.chart a).head,rfl⟩
  rintro x y ⟨i,rfl,rfl⟩
  exact e i

#print axioms model

end Scheme
end
end SCG.Graph
