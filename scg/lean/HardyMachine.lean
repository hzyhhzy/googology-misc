import HardyExpansion

namespace SCG.Hardy
open scoped Classical
noncomputable section

open F
variable {x y a : F} {n m k : ℕ} {f g : ℕ → F}

def pick (x : Trees) (h : x.val ≠ nil) : ℕ → F := (x.property.plan h).choose

theorem picked (x : Trees) (h : x.val ≠ nil) : Plan x.val (pick x h) :=
  (x.property.plan h).choose_spec

def go (x : Trees) (h : x.val ≠ nil) (n : ℕ) : Trees :=
  ⟨pick x h n,(picked x h).rooted x.property n⟩

theorem go_lt (x : Trees) (h : x.val ≠ nil) (n : ℕ) : go x h n < x :=
  (picked x h).lt n

def stage : Trees → ℕ → ℕ :=
  (inferInstance : IsWellOrder _ treeLT).wf.fix (C := fun _ => ℕ → ℕ)
    (fun x rec n => if h : x.val = nil then n else rec (go x h n) (go_lt x h n) (n+tick x.val))

theorem stage_rec (x : Trees) (n : ℕ) :
    stage x n = if h : x.val = nil then n else stage (go x h n) (n+tick x.val) := by
  rw [stage,WellFounded.fix_eq]

theorem stage_floor {x : Trees} (e : x.val = nil) (n) : stage x n = n := by
  rw [stage_rec,dif_pos e]

theorem stage_step (e : Rooted x) (p : Plan x f) (n : ℕ) :
    stage ⟨x,e⟩ n = stage ⟨f n,p.rooted e n⟩ (n+tick x) := by
  have v : x ≠ nil := ne_of_gt (nil_le.trans_lt (p.lt n))
  have j : go ⟨x,e⟩ v n = ⟨f n,p.rooted e n⟩ :=
    Subtype.ext (congrFun (plan_unique e (picked ⟨x,e⟩ v) p) n)
  rw [stage_rec,dif_neg v,j]

theorem successor (e : Rooted (a ++ leaf 0)) (n) :
    stage ⟨a ++ leaf 0,e⟩ n = stage ⟨a,preserve_delete e⟩ (n+1) := by
  rw [stage_step e (.zero a),tick_one]

theorem limit (e : Rooted x) (s : Sweep x f) (n) :
    stage ⟨x,e⟩ n = stage ⟨f n,s.rooted e n⟩ n := by
  rw [stage_step e (.copy s),tick_zero e s,Nat.add_zero]

def hardy (n : ℕ) := stage ⟨first n,first_rooted n⟩ n

#print axioms successor
#print axioms limit
#print axioms hardy

end
end SCG.Hardy
