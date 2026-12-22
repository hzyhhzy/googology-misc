import HardyGM.Places
import HardyGM.Tags
import GM.PivotMatch
import HardyBag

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


open Paint.ArmCodes
variable {πL : Place χ → List S}

def codeCount (n : ℕ) := (n+1+1)^n

theorem code_tame : Tame codeCount :=
  ((Tame.var.add (Tame.const 1)).add (Tame.const 1)).pow Tame.var

theorem code_card (n : ℕ) : Nat.card (ArmCodes.Code n) ≤ codeCount n := by
  have u := Rates.Features.words_bound (Fin (n+1)) n
  rw [Nat.card_fin] at u
  rw [← Nat.card_coe_set_eq] at u
  exact u

def armGain (n : ℕ) := 3^n*(3*n+34)

theorem arm_tame : Tame armGain :=
  ((Tame.const 3).pow Tame.var).mul (((Tame.const 3).mul Tame.var).add (Tame.const 34))

theorem word_gain (p : 0 < n) (t : ℕ) :
    3^t*(n+12+3*t+21) ≤ armGain t*n := by
  rw [armGain,Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have u := Nat.le_mul_of_pos_right (3*t+33) p
  rw [show 3*t+34 = (3*t+33)+1 by omega,Nat.add_mul,one_mul]
  omega

def armComparison (π : QuasiOrder β) (πL : Place χ → List S) (n : ℕ) (X : I → Labelled χ β)
    (x y : I) := matchArms π πL n (X x) (X y)

theorem match_fee (πL : Place χ → List S) (h : Shown P M w.start c)
    (l : j+1 ≤ w.top) (b : 1 ≤ c) (r : codeCount n ≤ c)
    (a : LabelBudget w c X D M i T π Y' rate d time L z) :
    Posted w c D (Records (armComparison π πL n X) time) M (i+5) (fun x => armGain (z x)*L x) := by
  let _ := (List.finite_length_le (Fin (n+1)) n).fintype
  have v : j ≤ w.top := by omega
  have t := Posted.finite (i := i) h v
    (show Fintype.card (ArmCodes.Code n) ≤ c from by rw [← Nat.card_eq_fintype_card];exact (code_card n).trans r)
    (allOf P (ArmCodes.Code n)) Eq (fun _ => rfl)
  let A := fun x : I => ↥(X x).place.L.arms
  let _ : ∀ x, Fintype (A x) := fun x => (X x).place.L.finite_arms.fintype
  let tag := fun x (a : A x) =>
    (ArmCodes.code n (πL (X x).place) a.val.π,(time x,(X x).label a.val))
  have u := Posted.product h v t (Posted.up a.paid (Nat.le_succ i))
  refine (Posted.words h l b u).rename (fun x => Upper.pack (tag x)) ?_ ?_ ?_
  · intro s x g y m
    obtain ⟨k,rfl⟩ := pack_mem m
    exact ⟨trivial,(a.used _ _ g _ k.property).1⟩
  · intro s x g
    have k : Fintype.card (A x) ≤ z x := by
      rw [← Nat.card_eq_fintype_card]
      simpa only [A,Nat.card_coe_set_eq] using a.arms s x g
    refine (bag_weight (u := tag x) k ?_).trans (word_gain (a.pos _) _)
    intro p
    change max 4 (rate (time x,(X x).label p.val))+8 ≤ _
    have := (a.used _ _ g _ p.property).2
    omega
  intro s x y _ _ m
  rcases Nat.lt_or_ge (time x) (time y) with q|q
  · left
    obtain ⟨f,hf,e⟩ := pack_match m
    let τ := fun z : Arm (X x).place.P.Γ => if p : z ∈ (X x).place.L.arms then
      (f ⟨z,p⟩).val else Arm.top _
    have t' : ∀ z (p : z ∈ (X x).place.L.arms), τ z = (f ⟨z,p⟩).val :=
      fun _ p => dite_eq_left p
    refine ⟨τ,?_,?_,?_,?_⟩
    · intro z p
      rw [t' z p]
      exact (f ⟨z,p⟩).property
    · intro a ha b hb g
      rw [t' a ha,t' b hb] at g
      exact congrArg Subtype.val (hf (Subtype.ext g))
    · intro z p
      rw [t' z p]
      exact (e ⟨z,p⟩).1
    intro z p
    rw [t' z p]
    exact Stamped.value (e ⟨z,p⟩).2 q
  exact .inr q

end PaintCost
#print axioms PaintCost.match_fee
end
end SCG.Hardy
