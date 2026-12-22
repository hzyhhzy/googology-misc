import GM.PivotStage
import GM.PivotBoth
import GraphMinor.GM19.CircleOrder

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

namespace Pivot
variable {rot : Pivot χ.Ω3}

variable {T : Palette P χ} {o : SurfaceOrientation S} {e : Set S}

def Right (o : SurfaceOrientation S) (U : Set S) (l : List S) :=
  ∀ a b c, l = [a,b,c] → o.pos U a b c

def Polar (rot : Pivot χ.Ω3) (o : SurfaceOrientation S) (x : ColouredPainting χ) :=
  ∀ e ∈ x.Γ.E, (tilde e).ncard = 3 → rot.active (x.φ e) →
    Right o (closure e) (x.Γ.γ e)

theorem cyclic {U : Set S} (w : IsClosedDisc U)
    {a b c : S} (ha : a ∈ discBd U) (hb : b ∈ discBd U) (hc : c ∈ discBd U)
    (u : a ≠ b) (v : a ≠ c) (t : b ≠ c) (h : o.pos U a b c) :
    o.pos U b c a := by
  obtain ⟨f,_,_,e,r⟩ := o.isDirection _ w
  rw [← e] at ha hb hc
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  have x : a ≠ b := fun d => u (congrArg f d)
  have y : a ≠ c := fun d => v (congrArg f d)
  have z : b ≠ c := fun d => t (congrArg f d)
  exact (r b c a z y.symm x.symm).mpr ((r a b c x z y).mp h).rotate

theorem listed {U : Set S} {a b c : S} (h : o.pos U a b c) :
    Right o U [a,b,c] := by
  rintro x y z e
  simp only [List.cons.injEq,and_true] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact h

-- Adapted from GraphMinor/GM19/Section4b.lean (theorem_4_2_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem fix {p : Spin} (m : e ∈ x.Γ.E) (d : (tilde e).ncard = 3) (a : Flip p)
    (h : ¬Right o (closure e) (x.Γ.γ e)) : Right o (closure e) (p.turn (x.Γ.γ e)) := by
  obtain ⟨i,j,k,z⟩ := x.Γ.exists_three m d
  have f := x.Γ.γ_nodup e m
  have g := x.Γ.γ_set e m
  rw [z] at h f g ⊢
  obtain ⟨_,_,u,v⟩ := (x.Γ.edge_shape e m).resolve_left (by intro t; have := t.1; omega)
  have l : i ∈ discBd (closure e) := v (by rw [← g]; simp)
  have b : j ∈ discBd (closure e) := v (by rw [← g]; simp)
  have c : k ∈ discBd (closure e) := v (by rw [← g]; simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at f
  have t := (o.pos_or u l b c f.1.1 f.1.2 f.2).resolve_left (fun e => h (listed e))
  have r := cyclic u l c b f.1.2 f.1.1 (Ne.symm f.2) t
  have q := cyclic u c b l (Ne.symm f.2) (Ne.symm f.1.2) (Ne.symm f.1.1) r
  rcases a with rfl|rfl|rfl
  · exact listed q
  · exact listed r
  exact listed t

theorem polarize (o : SurfaceOrientation S) (w : rot.Room T) (u : T.Allows s x) :
    ∃ t, T.Allows s (rot.rep t x) ∧ rot.Polar o (rot.rep t x) := by
  have a : ∀ e : Set S, ∃ p : Spin, e ∈ x.Γ.E → (tilde e).ncard = 3 →
      T.tri.on s (rot.act p (x.φ e)) ∧
      (rot.active (x.φ e) → Right o (closure e) (rot.word p (x.φ e) (x.Γ.γ e))) := by
    intro e
    by_cases m : e ∈ x.Γ.E
    case neg => exact ⟨1,fun t => (m t).elim⟩
    by_cases d : (tilde e).ncard = 3
    case neg => exact ⟨1,fun _ t => (d t).elim⟩
    have v := u.three e m (inner_three (x := x) m d) d
    by_cases h : rot.active (x.φ e) ∧ ¬Right o (closure e) (x.Γ.γ e)
    · obtain ⟨p,g,i⟩ := w s _ v h.1
      refine ⟨p,fun _ _ => ⟨i,fun _ => ?_⟩⟩
      rw [Motion.word,ite_eq_left h.1]
      exact fix (x := x) m d g h.2
    refine ⟨1,fun _ _ => ⟨by rwa [rot.one],fun z => ?_⟩⟩
    rw [Motion.word_one]
    exact not_not.mp fun k => h ⟨z,k⟩
  choose t z using a
  refine ⟨t,⟨?_,?_,?_⟩,?_⟩
  · intro e h b d
    rw [φ,skip _ d,rot.one]
    exact u.two _ h b d
  · intro e h _ d
    rw [φ,use _ d]
    exact (z e h d).1
  · intro e h i b
    rw [φ,skip _ (x.Γ.border_edge _ h b.1).1,rot.one]
    exact u.long _ h i b
  intro e h d
  rw [φ,rot.stays,γ,use _ d]
  exact (z e h d).2

#print axioms polarize

end Pivot

end Paint

end
end SCG.GMT
