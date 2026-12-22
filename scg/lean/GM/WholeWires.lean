import GM.Ties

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

namespace Ties
variable (a : Ties G H s t)
omit [Fintype W]

/-- Discard any dangling half of a target wire. This is needed before
identifying opposite ports, to keep branches for distinct wires disjoint. -/
def whole (d : Dart V) : Set (Dart W) := {u | u ∈ a.track d ∧ H.mate u ∈ a.track d}

omit [Fintype V] in
theorem whole_rev (d : Dart V) : a.whole (G.mate d) = a.whole d := by
  simp only [whole,a.track_rev]

omit [Fintype V] in
theorem complete (b : u ∈ a.whole d) : H.mate u ∈ a.whole d :=
  ⟨b.2,by rw [H.flip]; exact b.1⟩

theorem full_end (g : Sound G) (d : Dart V) : a.target d ∈ a.whole d := by
  refine ⟨a.touches d,?_⟩
  by_contra h
  have r := (a.track_conn d).go (fun z => z = a.target d)
    (by
      rintro u _ z k l rfl
      rcases l with b|rfl
      · exact a.end_only g k b.symm
      exact (h k).elim)
    _ (a.touches d) rfl _ (show a.target (G.mate d) ∈ a.track d from
      (a.track_rev d) ▸ a.touches (G.mate d))
  exact g.full d (a.inj (congrArg Prod.fst r))

theorem free (g : Sound G) (b : u ∈ a.track d) (c : z ∈ a.track d)
    (k : u.1 = z.1) (n : u ≠ z) : u.1 ∉ range a.φ := by
  intro y
  obtain ⟨e,rfl⟩ := a.saturated _ y
  have h : z ∈ a.track e := by
    rcases a.meet (a.touches e) b with rfl|rfl
    · exact c
    rwa [a.track_rev]
  exact n (a.end_only g h k.symm).symm

def freeStep (u z : Dart W) :=
  (u.1 = z.1 ∧ u.1 ∉ range a.φ) ∨ H.mate u = z

/-- Traversing the shortened branch uses only unmatched vertices
and complete wires. Consecutive turns in a triangle may be skipped. -/
theorem joined_whole (g : Sound G) (d : Dart V) :
    Joined a.freeStep (a.whole d) := by
  refine ⟨⟨_,a.full_end g d⟩,?_⟩
  intro P step u b h z c
  let Q (x : Dart W) := ∀ y ∈ a.whole d, x.1 = y.1 → P y
  have local_step : ∀ x ∈ a.whole d, P x → Q x := by
    intro x i t y j e
    by_cases n : x = y
    · exact n ▸ t
    exact step _ i _ j (Or.inl ⟨e,a.free g i.1 j.1 e n⟩) t
  have prop : ∀ x ∈ a.track d, ∀ y ∈ a.track d, move H x y → Q x → Q y := by
    rintro x i y j (e|rfl) q
    · exact fun w f u => q w f (e.trans u)
    have w : x ∈ a.whole d := ⟨i,j⟩
    exact local_step _ (a.complete w) (step _ w _ (a.complete w) (Or.inr rfl) (q x w rfl))
  exact (a.track_conn d).go Q prop _ b.1 (local_step _ b h) _ c.1 z c rfl

#print axioms full_end
#print axioms joined_whole

end Ties

end Cubic

end
end SCG.GMT
