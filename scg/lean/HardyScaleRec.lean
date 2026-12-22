import HardyScaleOrder
import HardyPrimrec

namespace SCG.Hardy
open scoped Classical
noncomputable section


variable {f g : ℕ → ℕ}

theorem repeat_nat (f : ℕ → ℕ) (n t : ℕ) : repeatFrom f t n =
    Nat.rec (motive := fun _ => ℕ) n (fun _ y => f y) t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [repeatFrom.last,ih]

theorem pulse_prim (k : ℕ) : Nat.Primrec (pulse k) := by
  induction k with
  | zero => exact Nat.Primrec.succ
  | succ k ih =>
    have q := Nat.Primrec.id.prec
      (ih.comp (Nat.Primrec.right.comp Nat.Primrec.right))
    have e := q.comp (Nat.Primrec.id.pair Nat.Primrec.succ)
    convert e using 1
    funext n
    simp only [Nat.unpaired,Nat.unpair_pair,id_eq]
    exact repeat_nat _ _ _

theorem scale_prim_iff : ScaleLe f g ↔
    ∃ V, Nat.Primrec V ∧ ∀ n m, V n ≤ m → f n ≤ g m := by
  constructor
  · intro h
    obtain ⟨k,u⟩ := scale_iff.mp h
    exact ⟨_,(pulse_prim k).comp Nat.Primrec.succ,u⟩
  rintro ⟨V,q,t⟩
  exact ⟨_,Tame.of_primrec q,t⟩

theorem tame_prim_iff : Tame f ↔ ∃ V, Nat.Primrec V ∧ ∀ n, f n ≤ V n := by
  constructor
  · rintro ⟨k,u⟩
    exact ⟨_,(pulse_prim k).comp Nat.Primrec.succ,u⟩
  rintro ⟨V,q,t⟩
  exact (Tame.of_primrec q).of_le t

#print axioms scale_prim_iff
#print axioms tame_prim_iff

end
end SCG.Hardy
