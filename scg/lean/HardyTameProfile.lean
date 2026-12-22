import HardyTameFree
import HardyUniform

namespace SCG.Hardy
open scoped Classical
noncomputable section


/-- The values over all p,t bounded by n have one common tame majorant. -/
def TameOn (F : ℕ → Amplifier) : Prop :=
  ∃ f, Tame f ∧ ∀ p t n, p ≤ n → t ≤ n → F p t ≤ f n

namespace TameOn
variable {F G : ℕ → Amplifier} {H C : ℕ → Profile}

theorem fixed (u : Amplifier) : TameOn (fun _ => u) :=
  ⟨_,u.tame,fun _ _ _ _ b => u.mono b⟩

theorem mul (h : TameOn F) (k : TameOn G) :
    TameOn (fun n => (F n).mul (G n)) := by
  obtain ⟨f,u,a⟩ := h
  obtain ⟨g,v,b⟩ := k
  exact ⟨_,u.mul v,fun _ _ _ i j => Nat.mul_le_mul (a _ _ _ i j) (b _ _ _ i j)⟩

theorem ramp (h : TameOn F) : TameOn (fun n => (F n).ramp) := by
  obtain ⟨f,u,a⟩ := h
  refine ⟨_,((((Tame.const 3).mul Tame.var).add u).add (Tame.const 9)).pow Tame.var,
    fun p t n i j => ?_⟩
  have e : (F p).inc t ≤ 3*n+f n+9 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 3 j) (a _ _ _ i j)) 9
  exact (Nat.pow_le_pow_right ((F p).inc.pos _) j).trans (Nat.pow_le_pow_left e _)

theorem wrap (h : TameOn (fun p => (H p).gain)) :
    TameOn (fun p => (H p).wrap) :=
  (fixed (Amplifier.const 2)).mul (h.mul (fixed Profile.pack))

theorem lower (h : TameOn (fun p => (H p).gain))
    (c : TameOn (fun p => (C p).gain)) :
    TameOn (fun p => ((H p).lower (C p)).gain) :=
  h.wrap.mul (c.mul h.wrap).ramp

theorem iter (c : TameOn (fun p => (C p).gain)) (i : ℕ) :
    TameOn (fun p => ((C p).iter i).gain) := by
  induction i with
  | zero => exact fixed (Amplifier.const 1)
  | succ _ ih => exact ih.lower c

theorem cut (h : TameOn F) : TameOn (fun p => (cutProfile (F p)).gain) :=
  (fixed (Amplifier.const 10020)).mul h

theorem charge (h : TameOn F) :
    ∃ k, ∀ p t, p ≤ t → connCharge (F p) t ≤ pulse k (t+1) := by
  obtain ⟨f,u,a⟩ := h
  obtain ⟨k,v⟩ := ((Tame.const 10000).mul (u.comp (Tame.var.add (Tame.const 1)))).add
    (Tame.const 5)
  exact ⟨k,fun p t j => le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (a p (t+1) (t+1) (j.trans (Nat.le_succ _)) le_rfl)) 5) (v _)⟩

end TameOn

namespace Allowance
variable {F G : ℕ → ℕ}

theorem tame_cap (u v i : ℕ) (h : Tame F) :
    Tame (fun p => cap u v (F p) i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact (ih.add (Tame.const u)).add (Tame.const 6)

theorem tame_initial (u v i : ℕ) (h : Tame F) (g : Tame G) :
    Tame (fun p => initial u v (F p) (G p) i) := by
  induction i with
  | zero => exact g
  | succ i ih =>
    exact (((ih.add (tame_cap u v i h)).add (Tame.const u)).add
      (Tame.const v)).add (Tame.const 16)

end Allowance

#print axioms TameOn.iter
#print axioms TameOn.charge

end
end SCG.Hardy
