import GM.Ports
import SCGJoinedLift

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V}
  {i j k : Slot} {σ τ : Spin}
variable {H : SCG.Graph W} {s : V → Spin} {t : W → Spin}
  {d e : Dart V} {u z : Dart W}

/-- An adjacency in the graph obtained by replacing each vertex by
the triangle on its three ports. Equality is permitted inside a triangle. -/
def move (G : SCG.Graph V) (d e : Dart V) := d.1 = e.1 ∨ G.mate d = e

omit [Fintype V] in
theorem back_move (G : SCG.Graph V) (d e : Dart V) : move G d e → move G e d := by
  rintro (a|rfl)
  · exact Or.inl a.symm
  exact Or.inr (G.flip _)

/-- The connected images of the ports. Each selected vertex in the target
has all three ports occupied in their prescribed positions. -/
structure Ties (G : SCG.Graph V) (H : SCG.Graph W) (s : V → Spin) (t : W → Spin) where
  φ : V → W
  inj : Function.Injective φ
  piece : Dart V → Set (Dart W)
  conn : ∀ d, Joined (move H) (piece d)
  unique : ∀ {d e u}, u ∈ piece d → u ∈ piece e → d = e
  glue : ∀ d, Touches (move H) (piece d) (piece (G.mate d))
  atPort : ∀ v i, (φ v,(t (φ v)).symm i) ∈ piece (v,(s v).symm i)

namespace Ties

variable (a : Ties G H s t)
section
omit [Fintype V] [Fintype W]

def track (d : Dart V) : Set (Dart W) := a.piece d ∪ a.piece (G.mate d)

theorem track_conn (d : Dart V) : Joined (move H) (a.track d) :=
  (a.conn d).union (a.conn _) (back_move H) (a.glue d)

theorem track_rev (d : Dart V) : a.track (G.mate d) = a.track d := by
  rw [track,G.flip,union_comm,track]

theorem meet (b : u ∈ a.track d) (c : u ∈ a.track e) :
    d = e ∨ d = G.mate e := by
  rcases b with b|b <;> rcases c with c|c
  · exact Or.inl (a.unique b c)
  · exact Or.inr (a.unique b c)
  · exact Or.inr (by rw [← a.unique b c,G.flip])
  exact Or.inl (G.flip.injective (a.unique b c))

def aim (v : V) := (t (a.φ v)).trans (s v).symm

def target (d : Dart V) := (a.φ d.1,(a.aim d.1).symm d.2)

theorem touches (d : Dart V) : a.target d ∈ a.track d := by
  have q := a.atPort d.1 (s d.1 d.2)
  rw [Equiv.symm_apply_apply] at q
  exact Or.inl q

theorem saturated (u : Dart W) (h : u.1 ∈ range a.φ) : ∃ d, a.target d = u := by
  obtain ⟨w,i⟩ := u
  obtain ⟨v,b⟩ := h
  change a.φ v = w at b
  subst w
  exact ⟨(v,a.aim v i),Prod.ext rfl ((a.aim _).symm_apply_apply _)⟩

end

omit [Fintype W] in
theorem end_only (g : Sound G) (h : u ∈ a.track d) (b : u.1 = a.φ d.1) :
    u = a.target d := by
  obtain ⟨e,rfl⟩ := a.saturated u ⟨_,b.symm⟩
  rcases a.meet (a.touches e) h with rfl|rfl
  · rfl
  exact (g.full d (a.inj b)).elim

end Ties

#print axioms Ties.end_only

end Cubic

end
end SCG.GMT
