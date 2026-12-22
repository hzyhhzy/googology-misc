import GM.Sectors
import HardyGM.Travel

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

open GraphMinor GraphMinor.GM19 GM19.TangleDatum Set

namespace PaintCost

def listBox (A : Set B) (n : ℕ) := {l : List B | l.length ≤ n ∧ ∀ x ∈ l, x ∈ A}

theorem listBox_card {A : Set B} (h : A.Finite) (n : ℕ) :
    (listBox A n).ncard ≤ (A.ncard+1)^n := by
  induction n with
  | zero =>
    rw [pow_zero,← ncard_singleton ([] : List B)]
    exact ncard_le_ncard (fun l e => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e.1))
  | succ n ih =>
    have p : listBox A (n+1) ⊆ insert [] (image2 List.cons A (listBox A n)) := by
      rintro (_|⟨a,l⟩) ⟨x,v⟩
      · exact mem_insert _ _
      exact Or.inr ⟨a,v a (by simp),l,⟨Nat.le_of_succ_le_succ x,fun y m => v y (by simp [m])⟩,rfl⟩
    have f : (listBox A n).Finite := finite_lists h n
    have m := ncard_le_ncard p ((h.image2 List.cons f).insert _)
    refine (m.trans (ncard_insert_le ..)).trans ?_
    rw [pow_succ',Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ((ncard_image2_le h f).trans (Nat.mul_le_mul_left _ ih))
      (Nat.one_le_pow _ _ (by omega))

def wheelCodes (n : ℕ) :=
  let t := n+1
  t*(t*(t*(t*(2^t * ((2*t+t+1)^n)))))

theorem wheelCodes_tame : Tame wheelCodes := by
  let p := Tame.var.add (Tame.const 1)
  exact p.mul (p.mul (p.mul (p.mul (((Tame.const 2).pow p).mul
    (((((Tame.const 2).mul p).add p).add (Tame.const 1)).pow Tame.var)))))

theorem wheel_code_count (n : ℕ) : (codeSet n).ncard ≤ wheelCodes n := by
  let N := ((Finset.range (n+1) : Finset ℕ) : Set ℕ)
  let U := (univ : Set Bool)
  let A := Sum.inl '' (U ×ˢ N) ∪ Sum.inr '' N
  let F := ((Finset.range (n+1)).powerset : Set (Finset ℕ))
  have nF : N.Finite := Finset.finite_toSet _
  have uF : U.Finite := finite_univ
  have fF : F.Finite := Finset.finite_toSet _
  have aF : A.Finite := ((uF.prod nF).image _).union (nF.image _)
  have nn : N.ncard = n+1 := by simp [N]
  have un : U.ncard = 2 := by simp [U]
  have fn : F.ncard = 2^(n+1) := by simp only [F,ncard_coe_finset,Finset.card_powerset,Finset.card_range]
  have an : A.ncard ≤ 2*(n+1)+(n+1) := by
    refine (ncard_union_le ..).trans ((Nat.add_le_add
      (ncard_image_le (uF.prod nF)) (ncard_image_le nF)).trans ?_)
    rw [ncard_prod,un,nn]
  have m : codeSet n ⊆ N ×ˢ N ×ˢ N ×ˢ N ×ˢ F ×ˢ listBox A n := by
    rintro ⟨_,_,_,_,t,l⟩ ⟨a,b,c,d,e,f,g⟩
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le a),Finset.mem_range.mpr (Nat.lt_succ_of_le b),
      Finset.mem_range.mpr (Nat.lt_succ_of_le c),Finset.mem_range.mpr (Nat.lt_succ_of_le d),
      Finset.mem_powerset.mpr e,f,?_⟩
    rintro (⟨x,k⟩|k) h
    · exact Or.inl ⟨_,⟨mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_of_le (g _ h))⟩,rfl⟩
    exact Or.inr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le (g _ h)),rfl⟩
  refine (ncard_le_ncard m (nF.prod (nF.prod (nF.prod (nF.prod (fF.prod (finite_lists aF n))))))).trans ?_
  simp only [ncard_prod,nn,fn,wheelCodes]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))))
  exact (listBox_card aF n).trans (Nat.pow_le_pow_left (Nat.succ_le_succ an) _)

end PaintCost
#print axioms PaintCost.wheel_code_count

end
end SCG.Hardy
