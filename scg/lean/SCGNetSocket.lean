import SCGGuard

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
variable {J M : Type} {Y : J → Type} [∀ j, Fintype (Y j)]
  {e : Net M Y} {f : d.Pt → e.Pt} {m : M}

structure Socket (d : Net L X) (e : Net M Y) (f : d.Pt → e.Pt) (l : L) (m : M) : Prop where
  kind : d.thin l ↔ e.thin m
  ends : ∀ c, ∃ b, f (d.foot l b).1 = (e.foot m c).1
  guard : ∀ c (q : Dart e.Pt), q.1 = (e.foot m c).1 → q ≠ e.foot m c →
    ∃ x, (e.graph.mate q).1 = f (d.atV (d.src l) x)

theorem leaves (d : Net L X) (l : L) (b : Bool) (x : X (d.src l)) :
    (d.graph.mate (d.foot l b)).1 ≠ d.atV (d.src l) x := by
  intro g
  have k := d.inner l b
  rw [g] at k
  exact d.self _ ((arm_at ..).mp k)

theorem Socket.label (h : d.Socket e f l m) (a : Routing d.graph e.graph f) (c : Bool) :
    ∃ b, a.arc (e.foot m c) (d.foot l b) := by
  obtain ⟨b,eq⟩ := h.ends c
  refine ⟨b,a.forces (d.full.used _) eq ?_⟩
  intro q t u
  obtain ⟨x,v⟩ := h.guard c q t u
  exact ⟨_,v,d.leaves _ _ x⟩

variable {x : d.Mid} {y : e.Mid}

theorem Socket.stubs (h : d.Socket e f x.val y.val) (a : Routing d.graph e.graph f) (c) :
    ∃ b, a.arc (e.mid y,stub c) (d.mid x,stub b) := by
  obtain ⟨b,k⟩ := h.label a c
  have g := a.reverse k
  rw [neck,neck] at g
  exact ⟨b,g⟩

theorem Socket.midpoint (h : d.Socket e f x.val y.val) (a : Routing d.graph e.graph f) :
    f (d.mid x) = e.mid y := by
  obtain ⟨b,u⟩ := h.stubs a false
  obtain ⟨c,v⟩ := h.stubs a true
  exact a.joint d.full u v (fun e => (by decide : stub false ≠ stub true)
    (a.distinct (e ▸ u) v)) rfl

theorem Socket.bridge_label (h : d.Socket e f x.val y.val) (a : Routing d.graph e.graph f) :
    a.arc (e.mid y,2) (d.mid x,2) := by
  have k := h.midpoint a
  obtain ⟨i,hi⟩ := (a.branch (d.mid x) (d.mid x,2)).mpr ⟨rfl,d.full.used _⟩
  rw [k] at hi
  have no (c : Bool) : i ≠ stub c := by
    obtain ⟨b,u⟩ := h.stubs a c
    rintro rfl
    have e : (2 : Slot) = stub b := congrArg Prod.snd (a.unique hi u)
    cases b <;> revert e <;> decide
  rcases slot_cases i with rfl|rfl|rfl
  · exact (no false rfl).elim
  · exact (no true rfl).elim
  exact hi

variable [Fintype J] [Fintype M]

theorem Socket.pass_bridge (h : d.Socket e f x.val y.val) (a : Routing d.graph e.graph f) :
    f (d.mid (d.mateMid x)) ∈ e.far y.val := by
  have k := h.bridge_label a
  have w := e.bridge_out y
  have u := a.crosses w k (fun q r v => by
    obtain rfl := only_out (narrow y.property) r w
    exact d.full.used _ (a.unique v k))
  have g : f (d.graph.mate (d.mid x,2)).1 ∈ e.far y.val := not_not.mp u.2
  rwa [bridge] at g

theorem Socket.pass_double (h : d.Socket e f l m) (a : Routing d.graph e.graph f)
    (u : ¬d.thin l) :
    ∃ b, f (d.foot (d.rev l) b).1 ∈ e.far m := by
  have v : ¬e.thin m := mt h.kind.mpr u
  obtain ⟨b,k⟩ := h.label a false
  have t := a.crosses (two_out v false) k (fun q r w => by
    obtain ⟨_,c,rfl⟩ := (leaving r).resolve_right (fun z => v z.choose)
    obtain ⟨b',k'⟩ := h.label a c
    rw [thick u] at w
    exact d.toAxis.apart l (congrArg (fun z : Dart d.Pt => d.home z.1) (a.unique w k')))
  have g : f (d.graph.mate (d.foot l b)).1 ∈ e.far m := not_not.mp t.2
  rw [thick u] at g
  exact ⟨b,g⟩

#print axioms Socket.pass_bridge
#print axioms Socket.pass_double

end Net
end
end SCG.Graph
