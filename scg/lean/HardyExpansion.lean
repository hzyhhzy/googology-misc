import SCGSlices

namespace SCG.Hardy
open scoped Classical
noncomputable section

open F
variable {x y a : F} {n m p : ℕ} {i : Idx} {P : F.Path} {f g : ℕ → F}

theorem tile_count (i : Idx) (a : F) (n : ℕ) :
    (tiles i a n).count = (a.count+1)*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tiles_succ,count_node,ih,Nat.mul_succ]
    omega

theorem post_count (p : ℕ) (P : F.Path) (n : ℕ) :
    (stack p P n).count = ((P.run nil).count+1)*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stack_succ,count_one,F.Path.count_run,ih,Nat.mul_succ]
    omega

theorem climb_count (p : ℕ) (a : F) (n : ℕ) :
    (climb p a n).count = (a.count+1)*n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [climb_succ,count_one,count_cat,ih,Nat.mul_succ]
    omega

theorem first_count (n : ℕ) : (first n).count = 3*n+12 := by
  rw [first,outside_run]
  simp only [frame,count_one,count_cat,crown,leaf,climb_count,S,count_nil]
  omega

theorem step_size (s : Plan x f) (n : ℕ) :
    (f n).count ≤ x.count*(n+1) := by
  have alg (u v t : ℕ) (e : t = v+1) :
      u+v*(n+1) ≤ (u+t)*(n+1) := by
    have h : u ≤ u*(n+1) := Nat.le_mul_of_pos_right u (Nat.succ_pos n)
    rw [Nat.add_mul,e,Nat.succ_mul]
    omega
  cases s with
  | zero t =>
    exact (Nat.le_add_right _ _).trans
      ((count_cat (x := t) (y := leaf 0)).symm.le.trans
       (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  | copy s =>
    cases s with
    | horizontal P i a =>
      rw [F.Path.count_run,F.Path.count_run (a := one i _),tile_count]
      apply alg
      simp [leaf]
    | vertical P p Q =>
      rw [F.Path.count_run,F.Path.count_run (a := one _ _),post_count]
      apply alg
      rw [count_one,F.Path.count_run]; simp [leaf]
    | marked P p a =>
      rw [F.Path.count_run,F.Path.count_run (a := one _ _),climb_count]
      apply alg
      simp [mark]

theorem strict_sweep (s : Sweep x f) : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases s with
  | horizontal P i a => exact P.strictMono (tiles_lt ..)
  | vertical P p Q => exact P.strictMono (stack_lt ..)
  | marked P p a => exact P.strictMono (climb_lt ..)

theorem first_strict : StrictMono first := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact outside.strictMono (climb_lt 3 S (n+1))

theorem plan_unique (e : Rooted x) (p : Plan x f) (q : Plan x g) : f = g := by
  funext n
  let u : Trees := ⟨f n,p.rooted e n⟩
  let v : Trees := ⟨g n,q.rooted e n⟩
  have eq : (f n).rawWord = (g n).rawWord := (p.expansion e n).symm.trans (q.expansion e n)
  have z : Represents (f n) (concrete v).val :=
    (show (concrete v).val.val.raw = (g n).rawWord from concrete_rep v).trans eq.symm
  have h : u = v := toInitial.injective (Subtype.ext ((concrete_rep u).unique z))
  exact congrArg Subtype.val h

def tick (x : F) := if ∃ a, x = a ++ leaf 0 then 1 else 0

theorem tick_one (a : F) : tick (a ++ leaf 0) = 1 :=
  if_pos ⟨a,rfl⟩

theorem tick_zero (e : Rooted x) (s : Sweep x f) : tick x = 0 := by
  apply if_neg
  rintro ⟨a,rfl⟩
  have h := plan_unique e (.copy s) (.zero a)
  have u := strict_sweep s (Nat.lt_succ_self 0)
  rw [h] at u
  exact (lt_irrefl _ u)

theorem tick_le (x : F) : tick x ≤ 1 := by unfold tick; split <;> omega

#print axioms step_size
#print axioms first_count
#print axioms tick_zero

end
end SCG.Hardy
