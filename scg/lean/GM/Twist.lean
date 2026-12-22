import GM.Spin
import SCGDisplay

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

namespace Spin
variable {V W : Type} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}
  {a : Set V} {b : Set W} {u v : Spin} {k i : ℕ}

/-- The new position of an old port is determined by the inverse. -/
def pos (u : Spin) (k i : ℕ) : ℕ :=
  if h : k = 3 ∧ i < 3 then (u.symm ⟨i,h.2⟩).val else i

theorem pos_lt (u : Spin) (h : i < k) : pos u k i < k := by
  unfold pos
  split
  next c => exact Nat.lt_of_lt_of_eq (Fin.isLt _) c.1.symm
  next => exact h

theorem pos_val (u : Spin) (h : k = 3) (i : Slot) : pos u k i.val = (u.symm i).val :=
  dite_eq_left ⟨h,i.isLt⟩

@[simp] theorem pos_one (k i : ℕ) : pos 1 k i = i := by
  unfold pos
  split <;> rfl

theorem pos_mul (u v : Spin) (k i : ℕ) : pos u k (pos v k i) = pos (u.trans v) k i := by
  by_cases h : k = 3 ∧ i < 3
  · let a : Slot := ⟨i,h.2⟩
    change pos u k (pos v k a.val) = _
    rw [pos_val _ h.1, pos_val _ h.1]
    exact (pos_val (u.trans v) h.1 a).symm
  simp only [pos,dite_eq_right h]

theorem pos_inv (u : Spin) (k i : ℕ) : pos u k (pos u.symm k i) = i := by
  rw [pos_mul,Equiv.self_trans_symm]
  exact pos_one k i

def spin (u : Spin) (l : Number G a) : Number G a where
  port e := pos u (G.width a) (l.port e)
  lt h := pos_lt _ (l.lt h)
  inj := by
    intro e h d z t
    apply l.inj h z
    have c := congrArg (pos u.symm (G.width a)) t
    simp only [pos_mul,Equiv.symm_trans_self,show Equiv.refl (Fin 3) = (1 : Spin) from rfl,pos_one] at c
    exact c
  cover := by
    intro i h
    obtain ⟨e,b,g⟩ := l.cover _ (pos_lt u.symm h)
    exact ⟨e,b,by rw [g,pos_inv]⟩

theorem num_ext {l m : Number G a} (h : ∀ e, l.port e = m.port e) : l = m := by
  cases l
  cases m
  congr
  exact funext h

@[simp] theorem spin_one (l : Number G a) : spin 1 l = l :=
  num_ext (fun _ => pos_one _ _)

theorem spin_mul (u v : Spin) (l : Number G a) :
    spin u (spin v l) = spin (u.trans v) l :=
  num_ext (fun _ => pos_mul _ _ _ _)

theorem spin_fits (u : Spin) {l : Number G a} {r : Number H b} (t : l.Fits r) :
    (spin u l).Fits (spin u r) := by
  obtain ⟨w,f,m,c⟩ := t
  refine ⟨w,f,m,?_⟩
  intro e d h z t
  apply c h z
  change pos u (G.width a) _ = pos u (H.width b) _ at t
  rw [w] at t
  have v := congrArg (pos u.symm (H.width b)) t
  simp only [pos_mul,Equiv.symm_trans_self,show Equiv.refl (Fin 3) = (1 : Spin) from rfl,pos_one] at v
  exact v

#print axioms spin_fits
end Spin

end
end SCG.GMT
