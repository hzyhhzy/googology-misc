import HardyStretch
import HardyLengths

namespace SCG.Hardy
open scoped Classical
noncomputable section

open F
variable {x y : F} {l : List Trees} {m n j k h : ℕ} {f : ℕ → ℕ}

/-- Finite descent in the BM4 initial segment. No uniform online choice
of the next term is required. The control parameter advances at every term. -/
def Below (f : ℕ → ℕ) : ℕ → F → List Trees → Prop
  | _, _, [] => True
  | n, x, y::l => y.val < x ∧ y.val.count ≤ f n ∧ Below f (n+1) y.val l

theorem value_stop (ex : Rooted x) (ey : Rooted y) (d : y ≤ x) (c : y.count ≤ m) :
    ∃ b, m ≤ b ∧ value x m = value y b := by
  obtain ⟨b,p,q⟩ := stop_at (x := ⟨x,ex⟩) (y := ⟨y,ey⟩) d c
  exact ⟨b,p,by rw [value_eq ex,value_eq ey]; exact q⟩

theorem follow_run (bound : ∀ i, 4*f i+3 ≤ tower h i)
    (run : Below f j x l) (ex : Rooted x) (e : tower h j ≤ m) :
    j+l.length ≤ value (stretch x) m := by
  induction l generalizing j x m with
  | nil =>
    rw [List.length_nil,Nat.add_zero,value_eq (stretch_root ex)]
    exact ((tower.id_le h j).trans e).trans (input_le ..)
  | cons y l ih =>
    obtain ⟨v,s,q⟩ := run
    have u := stretch_room y.property 1
    have a : (stretch y.val ++ padTail 1).count ≤ m :=
      (room_count y.val 1).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 4 s) 3).trans
        ((bound j).trans e))
    obtain ⟨b,p,r⟩ := value_stop (stretch_root ex) u (spaced v 1).le a
    obtain ⟨c,d,t⟩ := wait_many u b
    have g := (tower.shift h j).trans
      ((Nat.pow_le_pow_right Nat.zero_lt_two (e.trans p)).trans d)
    rw [r,t,List.length_cons,show j+(l.length+1) = (j+1)+l.length by omega]
    exact ih q y.property g

theorem spend (bound : ∀ i, 4*f i+3 ≤ tower h i)
    (run : Below f n x l) (ex : Rooted x) (c : 4*x.count+3*h+n ≤ m) :
    n+l.length ≤ hardy m := by
  have u := stretch_room ex h
  have q : (stretch x ++ padTail h).count ≤ m :=
    (room_count x h).trans (by omega)
  obtain ⟨b,p,r⟩ := enter_hardy ⟨_,u⟩ q
  obtain ⟨d,w,t⟩ := wait_many u b
  rw [r,← value_eq u,t]
  exact follow_run bound run ex ((tower.rise h (by omega : n ≤ b)).trans w)

theorem enough (f : ℕ → ℕ) (w : Elementary f) :
    ∃ h, ∀ n p l, Below f n (first p) l → n+l.length ≤ hardy (12*p+n+3*h+48) := by
  obtain ⟨h,u⟩ := (((Elementary.const 4).mul w).add (Elementary.const 3))
  refine ⟨h,fun n p l r => spend u r (first_rooted p) ?_⟩
  rw [first_count]
  omega

/-- The remaining graph-specific sufficient condition. -/
def Controlled (P : ℕ → ℕ) : Prop :=
  ∃ f, Elementary f ∧ ∀ n t, Multi (n+1) t →
    ∃ l, Below f n (first (P n)) l ∧ t.length ≤ l.length

theorem upper_certificate {P : ℕ → ℕ} (v : Controlled P) :
    ∃ h, ∀ n t, Multi (n+1) t → n+t.length ≤ hardy (12*P n+n+3*h+48) := by
  obtain ⟨f,g,p⟩ := v
  obtain ⟨h,w⟩ := enough _ g
  refine ⟨h,fun n t e => ?_⟩
  obtain ⟨l,r,j⟩ := p n t e
  exact (Nat.add_le_add_left j n).trans (w n _ _ r)

theorem upper [IsWellFounded _ (Next subcubic)] {P : ℕ → ℕ} (v : Controlled P) :
    ∃ h, ∀ n, n+scg n ≤ hardy (12*P n+n+3*h+48) := by
  obtain ⟨h,p⟩ := upper_certificate v
  refine ⟨h,fun n => ?_⟩
  obtain ⟨t,q,e⟩ := scg_has n
  rw [← e]
  exact p n t q

#print axioms enough
#print axioms upper_certificate
#print axioms upper

end
end SCG.Hardy
