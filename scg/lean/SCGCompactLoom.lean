import SCGSmallPanel

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
namespace Loom
variable {I L W : Type} {A : Loom I L} {i : I} {s : ℕ}
  [Fintype I] [Fintype L] [Fintype W]

def compact (s : ℕ) := 11*Scale.m s+16

theorem small_disc {n : ℕ} (h : n*n ≤ 16*n + 102*(Scale.m s*Scale.m s) + 102*s) :
    3*n ≤ 31*Scale.m s + 48 := by
  let m := Scale.m s
  have e : 36*s ≤ m*m := by
    unfold m Scale.m
    rw [Nat.add_mul,Nat.mul_add (3*s),Nat.mul_add 6]
    omega
  change 3*n ≤ 31*m + 48
  by_contra! u
  have g := Nat.mul_lt_mul_of_lt_of_lt (show 31*m < 3*n-48 by omega)
      (show 31*m < 3*n by omega)
  rw [Nat.mul_mul_mul_comm 31,Nat.sub_mul,Nat.mul_mul_mul_comm 3,← Nat.mul_assoc 48] at g
  change n*n ≤ 16*n + 102*(m*m) + 102*s at h
  omega

theorem central (z : A.Trim) (e : A.budget i = s)
    (m : Minor (Clique W) A.graph.Adj) (h : ∀ j, Meets (m.part j) (A.seam.area {i})) :
    Fintype.card W ≤ compact s := by
  let inside : Set W := {j | m.part j ⊆ A.seam.area {i}}
  let M := restrictClique m ((↑) : ↥inside → W) Subtype.val_injective
  have p := small_disc (panel_bound z M e (fun j => j.property))
  rw [mass.subtype] at p
  have u : mass insideᶜ ≤ 2*s := cross_count m z e h
  have g := mass.compl inside
  have b : 3*s ≤ Scale.m s := Nat.le_add_right ..
  unfold compact
  omega

theorem compact_le (s : ℕ) : compact s ≤ threshold s := by
  have p : 6 ≤ Scale.m s := Nat.le_add_left ..
  have q := Nat.mul_le_mul_right (Scale.m s) p
  unfold compact threshold Scale.cap Scale.grid
  omega

variable [Nonempty I]
theorem Cover.tiny (h : A.Cover s) (z : A.Trim) (m : Minor (Clique W) A.graph.Adj) :
    Fintype.card W ≤ compact s := by
  by_cases p : 2*s < Fintype.card W
  · obtain ⟨i,u⟩ := clique_sink A.toAxis Sigma.fst m p
    rcases h i with e|⟨v,k,w⟩
    · have g := A.seam.around (Joined.single i) (show i ∈ ({i} : Set I) from rfl)
        (k := s) (fun l y => by
          rw [A.seam_w]
          exact (A.fits _).trans_eq ((congrArg A.budget (show A.src l = i from y.1)).trans e))
      exact central z e m (fun j => g.meet (m.connected j) (fun l x y => u l x y j))
    obtain ⟨d⟩ := w.enclosure
    have r := d.clique m (fun j => (w.around k).meet (m.connected j) (fun l x y => u l x y j))
    unfold compact Scale.m
    omega
  unfold compact Scale.m
  omega

theorem Cover.exclude_compact {C : Type} (h : A.Cover s) (z : A.Trim)
    (D : Drum.Palette C) (a : C) (u : compact s < D.M) : ¬(D.control a).Top A.graph := by
  intro v
  obtain ⟨m⟩ := D.clash a v
  have r := h.tiny z m
  rw [Fintype.card_fin] at r
  omega

#print axioms Cover.exclude_compact

end Loom
end
end SCG.Graph
