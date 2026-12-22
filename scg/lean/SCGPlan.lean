import SCGCrest

namespace SCG.F

variable {i j : Idx} {p q n : ℕ} {a b t x y : F} {P Q : Path} {f : ℕ → F}

/-- The three nontrivial families of immediate predecessor forests.
The parameter is exactly the BM4 expansion index, including zero. -/
inductive Sweep : F → (ℕ → F) → Prop
  | horizontal (P : Path) (i : Idx) (a : F) :
    Sweep (P.run (one i (a ++ leaf 0))) (fun n => P.run (tiles i a (n+1)))
  | vertical (P : Path) (p : ℕ) (Q : Path) (h : Q.live ↑(p+1)) :
    Sweep (P.run (one ↑p (Q.run (leaf (p+1))))) (fun n => P.run (stack p Q (n+1)))
  | marked (P : Path) (p : ℕ) (a : F) (hi : Hi ⊤ a) :
    Sweep (P.run (one ↑p (a ++ mark))) (fun n => P.run (climb p a (n+1)))

theorem Sweep.run (s : Sweep x f) (Q : Path) :
    Sweep (Q.run x) (fun n => Q.run (f n)) := by
  cases s with
  | horizontal P i a =>
    simpa only [Path.run_thenAt] using Sweep.horizontal (Q.thenAt P) i a
  | vertical P p T h =>
    simpa only [Path.run_thenAt] using Sweep.vertical (Q.thenAt P) p T h
  | marked P p a h =>
    simpa only [Path.run_thenAt] using Sweep.marked (Q.thenAt P) p a h

theorem Sweep.rooted (s : Sweep x f) (r : Rooted x) (n : ℕ) : Rooted (f n) := by
  cases s with
  | horizontal => exact preserve_horizontal r _
  | vertical _ _ _ h => exact preserve_vertical h r _
  | marked _ _ _ h => exact preserve_climb h r _

theorem Sweep.approaches (s : Sweep x f) (r : Physical x) : Approaches x f := by
  cases s with
  | horizontal P i a => exact (approach_horizontal i a).run P
  | vertical P p Q h => exact (approach_vertical h).run P
  | marked P p a h => exact (approach_climb h (box_before_mark h (P.norm_sub r)).2.1).run P

theorem Sweep.lt (s : Sweep x f) (n : ℕ) : f n < x := by
  cases s with
  | horizontal P i a =>
    exact P.strictMono (lt_arg (lt_cat.mpr (by simp [leaf,one])))
  | vertical P p Q h =>
    exact P.strictMono (one_lt_one.mpr (Q.strictMono (stack_lt_leaf _ _ _)))
  | marked P p a h =>
    exact P.strictMono (one_lt_one.mpr (cat_lt_cat.mpr (climb_lt_marker _ _ _)))

/-- At entry to an ordinary node, any request still running at level p
must be at most one above the node. This includes requests inside markers. -/
theorem Walk.root_bound (w : Walk ↑p a j b) (l : AtMost ↑q a) : p ≤ q := by
  obtain ⟨_,_,r,u,_⟩ := w.exists_root l
  exact WithTop.coe_le_coe.mp (r.trans u)

theorem Walk.child_bound (w : Walk ↑p a ↑p b) (n : Physical a) (h : Box q a) : p ≤ q+1 := by
  rcases w.split ⊤ with g|g
  · have m := hi_top_all (hi_high ⊤ a) (n.high ⊤) h.limit
    obtain ⟨_,_,_,⟨rfl,u,d⟩,r⟩ := g.exists_root m
    rcases r with ⟨e,_⟩|r
    · exact (WithTop.coe_ne_top e).elim
    exact r.root_bound (d.under_of_le u).atMost
  exact g.root_bound h.child

inductive Tip : F → Prop
  | done {x : F} {f : ℕ → F} : Sweep x f → Tip x
  | zero (a : F) : Tip (a ++ leaf 0)
  | high (a : F) : Tip (a ++ mark)
  | pending (p : ℕ) (Q : Path) (h : Q.live ↑(p+1)) : Tip (Q.run (leaf (p+1)))

theorem Tip.skip (g : Tip x) (i : Idx) (a : F) : Tip (node i a x) := by
  cases g with
  | done s => exact .done (s.run (.skip i a .hole))
  | zero t => exact .zero (node i a t)
  | high t => exact .high (node i a t)
  | pending p Q h => exact .pending p (.skip i a Q) h

theorem Tip.enter (g : Tip a) (n : Physical (one i a)) : Tip (one i a) := by
  cases g with
  | done s => exact .done (s.run (.enter i .hole))
  | zero t => exact .done (.horizontal .hole i t)
  | high t =>
    cases i using WithTop.recTopCoe with
    | top =>
      have h := all_one.mp (all_cat.mp (shape_top.mp n.hd)).2
      exact (lt_irrefl _ h).elim
    | coe p => exact .done (.marked .hole p t (hi_of_last n.args))
  | pending p Q h =>
    cases i using WithTop.recTopCoe with
    | top => exact .pending p (.enter ⊤ Q) ⟨le_top,h⟩
    | coe q =>
      have w : Walk ↑(p+1) (Q.run (leaf (p+1))) ↑(p+1) nil := Path.walk h (.root le_rfl)
      have m := w.child_bound n.args n.box
      rcases (show p ≤ q by omega).eq_or_lt with rfl|r
      · exact .done (.vertical .hole p Q h)
      exact .pending p (.enter ↑q Q) ⟨WithTop.coe_le_coe.mpr r,h⟩

theorem Tip.single (i : Idx) : Tip (one i nil) := by
  cases i using WithTop.recTopCoe with
  | top => exact .high nil
  | coe p =>
    cases p with
    | zero => exact .zero nil
    | succ p => exact .pending p .hole trivial

theorem tip_of_ne (n : Physical x) (e : x ≠ nil) : Tip x := by
  induction x with
  | nil => contradiction
  | node i a t ia it =>
    by_cases te : t = nil
    · subst t
      by_cases ae : a = nil
      · subst a
        exact Tip.single i
      exact (ia n.args ae).enter n
    exact (it n.rest te).skip _ _

inductive Plan : F → (ℕ → F) → Prop
  | zero (a : F) : Plan (a ++ leaf 0) (fun _ => a)
  | copy {x : F} {f : ℕ → F} : Sweep x f → Plan x f

theorem Rooted.plan (n : Rooted x) (e : x ≠ nil) : ∃ f, Plan x f := by
  cases tip_of_ne n.1 e with
  | done s => exact ⟨_,.copy s⟩
  | zero a => exact ⟨_,.zero a⟩
  | high a =>
    have h := all_one.mp (all_cat.mp n.2).2
    exact ((WithTop.coe_lt_top _).not_ge h).elim
  | pending p Q h =>
    have w : Walk ↑(p+1) (Q.run (leaf (p+1))) ↑(p+1) nil := Path.walk h (.root le_rfl)
    have := w.root_bound n.2
    omega

theorem Plan.rooted (s : Plan x f) (h : Rooted x) (n : ℕ) : Rooted (f n) := by
  cases s with
  | zero => exact preserve_delete h
  | copy m => exact m.rooted h n

theorem Plan.lt (s : Plan x f) (n : ℕ) : f n < x := by
  cases s with
  | zero => exact lt_cat.mpr (by simp [leaf,one])
  | copy m => exact m.lt n

theorem Plan.cofinal (s : Plan x f) (h : Rooted x) (g : Rooted y) (l : y < x) :
    ∃ n, y ≤ f n := by
  cases s with
  | zero => exact ⟨0,lt_cat_leaf0 l⟩
  | copy m =>
    obtain ⟨n,k⟩ := m.approaches h.1 g.1 l
    exact ⟨n,k.le⟩

#print axioms Rooted.plan
#print axioms Plan.rooted
#print axioms Plan.cofinal
end SCG.F
