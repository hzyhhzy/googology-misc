import HardyProduct
import HardySum
import HardyMinimal
import SCGHigman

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

def wordPrice (f : A → ℕ) : List A → ℕ
  | [] => 16
  | x::l => 2*wordPrice f l+f x+3*(l.length+1)+21

def wordStep (f : A → ℕ) (l : List A) :=
  sumPrice (fun _ => 4) (prodPrice f (Record.rates (wordPrice f))) (headTail l)

theorem wordStep_cons (f : A → ℕ) (x : A) (l : List A) :
    wordStep f (x::l) = max (f x) (wordPrice f l + 1) + 13 := rfl

theorem word_gap (f : A → ℕ) : Enough (tails D R) (wordPrice f) (wordStep f) := by
  constructor
  · intro l
    change 3*l.length + _ + 7 ≤ _
    cases l with
    | nil => exact le_rfl
    | cons x l => rw [wordStep_cons,wordPrice,List.length_cons]; omega
  rintro _ l ⟨x,rfl⟩
  simp only [wordStep_cons,wordPrice]
  omega

theorem word_weight (v : l.length ≤ n) (b : ∀ x ∈ l, f x ≤ d) :
    wordPrice f l ≤ 3^l.length*(d+3*n+21) := by
  induction l with
  | nil => simp [wordPrice]
  | cons x l ih =>
    rw [wordPrice,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc]
    rw [List.length_cons] at v
    have h := ih (by omega) (fun _ p => b _ (List.mem_cons_of_mem _ p))
    have t := b x (List.mem_cons_self ..)
    have u : d+3*n+21 ≤ 3^l.length*(d+3*n+21) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    omega

theorem word_rule (h : Tiered D R M n c f) :
    QuantRule (tails D R) (budget (n+2*j+10)) M (c+2*n+3*j+32) (wordPrice f) (wordStep f) := by
  intro Q q Y N v _ _ k
  have a : Tiered Y (Subword R) N n c (Record.rates (wordPrice f)) :=
    k.relax (Nat.zero_le _) (budget_large _) (fun _ => le_rfl) (fun _ => le_rfl)
  have b : Tiered (D.pull q) R N n c f := h.pull q v
  have u : Tiered ((D.pull q).pair Y) (both R (Subword R)) N
      (n+j+5) (c+n+j+13) (prodPrice f (Record.rates (wordPrice f))) :=
    Tiered.join (Tiered.product b a) (by omega) (by omega)
  have z : Tiered (allOf Q Unit) Eq N (n+j+5) (c+n+j+13) (fun _ => 4) := by
    have l := Tiered.finite (allOf Q Unit) Eq N (fun _ => rfl)
    rw [Fintype.card_unit] at l
    exact Tiered.join l (by omega) (by omega)
  have d := Tiered.join (Tiered.sum z u)
    (show _ ≤ n+2*j+10 by omega) (show _ ≤ c+2*n+3*j+32 by omega)
  apply d.rename headTail
  · rintro s (_|⟨x,l⟩) e
    · exact trivial
    exact ⟨e.1 _ (List.mem_cons_self ..),e.2 _ ⟨x,rfl⟩⟩
  · exact fun _ _ _ => le_rfl
  rintro s (_|⟨x,l⟩) (_|⟨y,m⟩) _ _ e
  · exact .nil _
  · exact .nil _
  · cases e
  cases e with | right a => exact .cons a.1 a.2

theorem Tiered.words (h : Tiered D R M n c f) :
    Tiered D.words (Subword R) M (n+3*j+14) (c+3*n+6*j+55) (wordPrice f) := by
  have a := from_fee (quant_minimal (word_rule h) (word_gap f) (budget_large _)
    (budget_ctrl _) (Short.of_name (Named.index (n+2*j+10))))
  exact Tiered.join a (by omega) (by omega)

#print axioms word_weight
#print axioms Tiered.words

end
end SCG.Hardy
