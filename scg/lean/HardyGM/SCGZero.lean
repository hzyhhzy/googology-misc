import HardyGM.SCGFiniteFGH

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

open SCG.F

/-- Only the number of top-level trees matters at input zero. -/
private def breadth : F → ℕ
  | .nil => 0
  | .node _ _ t => breadth t + 1

private theorem path_breadth (P : F.Path) (i j : Idx) (a b : F) :
    breadth (P.run (one i a)) = breadth (P.run (one j b)) := by
  induction P with
  | hole => rfl
  | skip _ _ _ ih => exact congrArg Nat.succ ih
  | enter => rfl

private theorem sweep_breadth {x : F} {f : ℕ → F} (s : Sweep x f) :
    breadth (f 0) = breadth x := by
  cases s with
  | horizontal P i a => exact path_breadth P i i a _
  | vertical P p Q _ => exact path_breadth P ↑p ↑p (Q.run nil) _
  | marked P p a _ => exact path_breadth P ↑p ↑p (a ++ nil) _

private theorem stage_start (x : Trees) (e : breadth x.val = 1) : stage x 0 = 1 := by
  induction x using (inferInstance : IsWellOrder _ treeLT).wf.induction with
  | h x ih =>
    have t : x.val ≠ nil := by intro a; rw [a] at e; exact Nat.zero_ne_one e
    obtain ⟨f,g⟩ := x.property.plan t
    have aux {y : F} (r : Rooted y) {s : ℕ → F} (u : Plan y s) (a : breadth y = 1)
        (d : ∀ z : Trees, treeLT z ⟨y,r⟩ → breadth z.val = 1 → stage z 0 = 1) :
        stage ⟨y,r⟩ 0 = 1 := by
      cases u with
      | zero b =>
        have l : b = nil := by
          cases b with
          | nil => rfl
          | node _ _ c =>
            change breadth (c ++ leaf 0)+1 = 1 at a
            cases c <;> simp [breadth,leaf,one] at a
        subst b
        rw [successor]
        exact stage_floor rfl _
      | copy s =>
        rw [limit r s]
        exact d _ (s.lt 0) ((sweep_breadth s).trans a)
    exact aux x.property g e ih

theorem hardy_zero : hardy 0 = 1 := stage_start _ rfl

theorem sscg_two (m : ℕ) : 2 ≤ lengthSSCG m := by
  let x : Code := ⟨0,id,fun _ => rfl⟩
  have b : ¬ simple (tag x 0 1) (tag x 0 0) := by
    intro u
    have z := tag_self u
    omega
  have a : Hardy.Plain (m+1) [tag x 0 1,tag x 0 0] := by
    refine ⟨by simp [b],?_,?_,trivial⟩
    · simp [Hardy.cost,tag_size,x]
    · simp [Hardy.cost,tag_size,x]
  exact @sscg_max wf_subcubic m _ a

#print axioms hardy_zero
#print axioms sscg_two

end
end SCG.GMT
