import HardyGM.Magnitude
import HardyGM.PostWords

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT SCG.GMT.SmallBag
namespace WidthCost
variable {α β Ω I : Type} [Preorder Ω] {w : Lane} {m : ℕ}

def rows (n : ℕ) := (n+1)^n
def subgraphs (n : ℕ) := 2^n*2^(n*n)
def tags (n : ℕ) := 2^n+rows n*2^(subgraphs n)
def extra (n : ℕ) := 1+rows n+tags n

theorem march_bound (m : ℕ) : Nat.card (MarchIn m) ≤ rows m := by
  let f : MarchIn m → Fin m → Option (Fin m) := fun l i => l.val[i.val]?
  have u : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases e : i < m
    · exact congrFun h ⟨i,e⟩
    have a := x.property.length_le_card
    have b := y.property.length_le_card
    rw [Fintype.card_fin] at a b
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  apply (Nat.card_le_card_of_injective f u).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  exact le_rfl

theorem graph_bound (m : ℕ) : Nat.card ((⊤ : SimpleGraph (Fin m)).Subgraph) ≤ subgraphs m := by
  let f : (⊤ : SimpleGraph (Fin m)).Subgraph → Set (Fin m) × Set (Fin m × Fin m) :=
    fun G => (G.verts,{p | G.Adj p.1 p.2})
  have u : Function.Injective f := by
    intro G H h
    refine SimpleGraph.Subgraph.ext (congrArg Prod.fst h) ?_
    exact funext (fun i => funext (fun j => propext
      (Set.ext_iff.mp (congrArg Prod.snd h) (i,j))))
  apply (Nat.card_le_card_of_injective f u).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_set,Fintype.card_set,
    Fintype.card_prod,Fintype.card_fin]
  exact le_rfl

theorem set_card (A : Type) [Finite A] : Nat.card (Set A) = 2^(Nat.card A) := by
  let _ := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_set]

theorem tag_bound (m : ℕ) : Nat.card (TypeTag m) ≤ tags m := by
  unfold TypeTag tags
  rw [Nat.card_sum,Nat.card_prod,set_card,set_card,Nat.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul (march_bound m)
    (Nat.pow_le_pow_right (by decide) (graph_bound m))) _

theorem rows_up (l : m ≤ n) : rows m ≤ rows n :=
  (Nat.pow_le_pow_left (Nat.succ_le_succ l) m).trans (Nat.pow_le_pow_right (Nat.succ_pos n) l)

theorem extra_up (l : m ≤ n) : extra m ≤ extra n := by
  have r := rows_up l
  have s := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have b : subgraphs m ≤ subgraphs n := Nat.mul_le_mul s
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul l l))
  exact Nat.add_le_add (Nat.add_le_add_left r _) (Nat.add_le_add s
    (Nat.mul_le_mul r (Nat.pow_le_pow_right (by decide) b)))

theorem extra_tame : Tame extra := by
  have h : Tame rows := (Tame.var.add (Tame.const 1)).pow Tame.var
  have u : Tame subgraphs := Tame.var.exp.mul (Tame.var.mul Tame.var).exp
  exact ((Tame.const 1).add h).add (Tame.var.exp.add (h.mul u.exp))

end WidthCost

#print axioms WidthCost.march_bound
#print axioms WidthCost.tag_bound
#print axioms WidthCost.extra_tame

end
end SCG.Hardy
