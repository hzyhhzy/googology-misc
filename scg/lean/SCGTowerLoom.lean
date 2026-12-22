import SCGTower
import SCGLoomLocal

namespace SCG.Tower
noncomputable section
open F Graph Graph.Unfolding
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
variable {x y z : High} {b : Bool} {s c d : State} {h : Fin 4} {i j : Idx} {l : F}
def State.tag (s : State) := 2*s.x.q + if s.sat then 1 else 0

theorem State.tag_eq (e : s.tag = c.tag) : s.x.q = c.x.q ∧ (s.sat ↔ c.sat) := by
  unfold State.tag at e
  by_cases a : s.sat <;> by_cases b : c.sat <;> simp [a,b] at e ⊢ <;> omega

def Tier.size (k : Tier) (n : ℕ) := n + 2*k.inner

theorem Tier.cost (k : Tier) (n : ℕ) : k.inner ≤ k.size n := by unfold size; omega

theorem State.budget (s : State) (n : ℕ) : s.tag ≤ s.tier.size n := by
  have h := s.ok.top
  rw [tag,Tier.size,Tier.inner_eq]
  split <;> omega

def slot (l : Half s) : Fin 4 := if l.2 then 0 else l.1.2.port

theorem slot_inj {l r : Half s} (e : source l = source r) (u : slot l = slot r) : l = r := by
  obtain ⟨⟨p,a⟩,i⟩ := l
  obtain ⟨⟨q,b⟩,j⟩ := r
  cases i <;> cases j <;> simp only [source,slot,if_true,if_false,Bool.false_eq_true] at e u
  · subst q
    rw [Link.inj u]
  · exact (a.step.pos u).elim
  · exact (b.step.pos u.symm).elim
  exact Prod.ext (child_inj e) rfl

theorem lead (l : Half s) : l.1.2.w ≤ (source l).1.tier.inner := by
  obtain ⟨⟨p,a⟩,i⟩ := l
  cases i
  · exact a.step.fits
  exact a.step.level.high.le

def loom (n : ℕ) (s : State) : Loom (Pos s) (Half s) where
  toAxis := machine.axis s
  budget i := i.1.tier.size n
  tag i := i.1.tag
  special i := i.1.tier.special
  weight l := l.1.2.w
  port l := (slot l).val
  bound i := i.1.budget n
  four l := l.1.2.step.four
  fits l := (lead l).trans (Tier.cost _ _)
  same _ := rfl
  number l := by
    have a := (slot l).isLt
    have b := l.1.2.step.four
    exact a.trans_le (b.trans ((lead l).trans (Tier.cost _ _)))
  unique a b := slot_inj a (Fin.ext b)

theorem trim (n : ℕ) (s : State) : (loom n s).Trim := by
  intro l
  refine ⟨(slot l).isLt,?_⟩
  exact (Nat.mul_le_mul_left 2 (lead l)).trans (Nat.le_add_left _ _)

variable {a : Pos s} {e : Link a.1} {f : Half s}

@[simp] theorem down_slot (a : Pos s) (e : Link a.1) : slot (down a e) = e.port := rfl

theorem link_at (d : (loom n s).src f = a) (m : (loom n s).port f ≠ 0) :
    ∃ z : Link a.1, f = down a z := by
  rcases f with ⟨⟨p,z⟩,b⟩
  cases b
  · obtain rfl : p = a := d
    exact ⟨z,rfl⟩
  exact (m rfl).elim

theorem edge_boundary (l : Half s) (e : k.inner < (loom n s).weight l) :
    k.Deep (source l).1.tier ↔ k.Deep (source (reverse l)).1.tier := by
  rcases l with ⟨⟨p,z⟩,b⟩
  cases b
  · exact z.step.boundary e
  exact (z.step.boundary e).symm

theorem edge_small (n : ℕ) (s : State) (k : Tier) (l : Half s)
    (e : k.Deep ((loom n s).src l).1.tier)
    (m : ¬ k.Deep ((loom n s).src ((loom n s).rev l)).1.tier) :
    (loom n s).weight l ≤ k.size n :=
  le_trans (le_of_not_gt fun b => m ((edge_boundary l (n := n) b).mp e)) (k.cost _)

#print axioms loom
#print axioms edge_small

end
end SCG.Tower
