import HardyGM.MarginFront

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.Surface GraphMinor.GM20
open SCG.GMT TreesOf Costs Set LargeCore Rates Flex
namespace Initial
variable {F : Fare} {p θ m k : ℕ} {T : Set GradedSurface}
  {G : ℕ → Fare} {J K W B H : ℕ → ℕ}

/-- The entire cost of the graph-minor reductions after the first clique
has been excluded, in terms of the margin of the simpler surface problem. -/
theorem reduced (h : PaintCost.SmallPage q false 2) :
    ∃ P, Tame P ∧ FasterFree P ∧ Based q P := by
  obtain ⟨A,plane⟩ := Plane.fixed
  obtain ⟨G,u,a,v⟩ := sharp_rate h
  have g := u.compose window_tame
  have e := joint plane profile shellThreshold_tame tariff_tame g (fun _ _ => a _)
  have t : Tame (tier A shellThreshold (fun p => G (window p))) := by
    have l := shellThreshold_tame
    exact (((Tame.const (Core.tier A)).max (((g.margin.add ((Tame.const 6).mul
      (l.pow (Tame.const 2)))).add ((Tame.const 4).mul l)).add (Tame.const 21))).add
      (Tame.const 3)).add (Tame.const 4)
  have b : Based q (tier A shellThreshold (fun p => G (window p))) := by
    have l := Based.threshold q
    have y := Based.comp v (Based.glass q)
    exact (((Based.const (Core.tier A)).option (((y.add ((Based.const 6).mul l.square)).add
      ((Based.const 4).mul l)).add (Based.const 21))).add (Based.const 3)).add (Based.const 4)
  have x := t.add (Tame.const 7)
  exact ⟨_,x.freeLayer,(e.convert t).free x,(b.add (Based.const 7)).free⟩

theorem fourth :
    ∃ P, Tame P ∧ FasterFree P ∧
      ∃ c, ∀ n, c ≤ n → ∀ p, shellThreshold p ≤ n → shellSurface p ≤ n →
        P p ≤ repeatFrom (pulse 4) c n := by
  obtain ⟨P,t,b,h⟩ := reduced PaintCost.small_two
  exact ⟨P,t,b,h.bounded⟩

theorem five :
    ∃ C, ∃ P, Tame P ∧ FasterFree P ∧ ∀ p,
      P p ≤ pulse 5 (max (shellThreshold p) (shellSurface p)+C) := by
  obtain ⟨P,t,b,u,v,h⟩ := reduced PaintCost.small_two
  obtain ⟨C,w⟩ := v.finish
  exact ⟨C,P,t,b,fun _ => (h _ _ (le_max_left ..) (le_max_right ..)).trans (w _)⟩

end Initial
#print axioms Initial.fourth
#print axioms Initial.five

end
end SCG.Hardy
