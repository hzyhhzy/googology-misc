import SCGNetMove
import SCGRings

/-! A reserved edge with the two ends indexed in arbitrary order.
The required neighbourhood condition only concerns the image of the vertex map. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W X : Type} {G : Graph V} {H : Graph W} {K : Graph X} {f : V → W}

structure Gate (G : Graph V) where
  pin : Bool → V
  line : G.Adj (pin false) (pin true)

namespace Gate
variable {g : Gate G} {h : Gate H} {k : Gate K} {b c : Bool}

def dart (g : Gate G) : Bool → Dart V
  | false => (g.pin false,g.line.choose)
  | true => G.mate (g.pin false,g.line.choose)

@[simp] theorem turn (g : Gate G) (b : Bool) : G.mate (g.dart b) = g.dart (!b) := by
  cases b
  · rfl
  exact G.flip _

@[simp] theorem start (g : Gate G) (b : Bool) : (g.dart b).1 = g.pin b := by
  cases b
  · rfl
  exact g.line.choose_spec

theorem diff (full : G.Full) (g : Gate G) : g.pin true ≠ g.pin false :=
  (g.start true).symm.trans_ne (full (g.dart false))

theorem injective (full : G.Full) (g : Gate G) : Function.Injective g.pin := by
  intro b c eq
  cases b <;> cases c
  · rfl
  · exact (g.diff full eq.symm).elim
  · exact (g.diff full eq).elim
  rfl

structure Held (g : Gate G) (h : Gate H) (f : V → W) : Prop where
  ends : ∀ c, ∃ b, f (g.pin b) = h.pin c
  neighbours : ∀ c w, H.Adj (h.pin c) w → ∃ v, f v = w

/-- Stronger form used before the three-edge sums are performed. -/
structure Rigid (g : Gate G) (h : Gate H) (f : V → W) : Prop where
  ends : ∀ c, ∃ b, f (g.pin b) = h.pin c
  lift : ∀ b w, H.Adj (f (g.pin b)) w → ∃ v, G.Adj (g.pin b) v ∧ f v = w

theorem rigid (a : Routing G H f) (sur : Function.Surjective f) (full : G.Full)
    (m : ∀ c, ∃ b, f (g.pin b) = h.pin c) : Rigid g h f := by
  refine ⟨m,?_⟩
  intro b w adj
  obtain ⟨v,rfl⟩ := sur w
  exact ⟨v,(a.adj_iff sur full _ _).mp adj,rfl⟩

end Gate

namespace Torso
variable {π : V → X} {u v : V} {x y : X}

theorem adjacent (t : Torso G K π) (full : G.Full)
    (one : (fiber π (π u)).Subsingleton) (a : G.Adj u v) : K.Adj (π u) (π v) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨k,h⟩ := t.cover (x := π u) (q := (u,i))
    ⟨rfl,fun g => full _ (one g (mem_fiber.mpr rfl))⟩
  exact ⟨k,((t.out (t.reverse h)).1 : π _ = _).symm⟩

theorem restore (t : Torso G K π) (onto : ∀ p, ∃ q, t.wire q p)
    (one : (fiber π x).Subsingleton) (two : (fiber π y).Subsingleton)
    (hu : π u = x) (hv : π v = y) (a : K.Adj x y) : G.Adj u v := by
  obtain ⟨i,e⟩ := a
  obtain ⟨⟨w,j⟩,h⟩ := onto (x,i)
  obtain rfl : w = u := one (t.out h).1 hu
  exact ⟨j,two (((t.out (t.reverse h)).1 : π _ = _).trans e) hv⟩

end Torso
end
end SCG.Graph
