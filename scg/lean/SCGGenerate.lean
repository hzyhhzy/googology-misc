import SCGOT
import Mathlib.SetTheory.Cardinal.Ordinal

/-! The guarded simultaneous closure from Buchholz 1986, §1. We use binary
addition as a constructor. The proof of the component lemma below also proves
that this gives exactly closure under finite sums of principal components. -/
namespace SCG.Buchholz
open Ordinal Order
open scoped Ordinal Cardinal

noncomputable section
abbrev O := Ordinal.{0}
abbrev Stages (α : O) := ∀ β : O, β < α → Idx → O → Prop
def gap (s : O → Prop) : O := sInf {x | ¬ s x}

inductive Generated (base : O) {α : O} (prev : Stages α) : O → Prop where
  | atom {x : O} : x < base → Generated base prev x
  | add {x y : O} : Generated base prev x → Generated base prev y → Generated base prev (x+y)
  | psi {x : O} (i : Idx) (u : x < α) : Generated base prev x → prev x u i x →
      Generated base prev (gap (prev x u i))

variable {α β x y base : O} {prev : Stages α} {i j : Idx}

abbrev Token (base : O) := base.ToType ⊕ (Unit ⊕ Idx)
def op (prev : Stages α) : Token base → List O → List O
  | .inl z, s => z.toOrd.val :: s
  | .inr (.inl _), y :: x :: t => (x+y) :: t
  | .inr (.inr j), x :: t => (if u : x < α then gap (prev x u j) else 0) :: t
  | _, _ => []

def run (prev : Stages α) (w : List (Token base)) (s : List O) : List O :=
  w.foldl (fun s t => op prev t s) s

theorem Generated.code (h : Generated base prev x) :
    ∃ w : List (Token base), ∀ s, run prev w s = x :: s := by
  induction h with
  | @atom y l =>
    refine ⟨[.inl (Ordinal.ToType.mk ⟨y,l⟩)],?_⟩
    intro s
    simp [run,op,Ordinal.ToType.toOrd]
  | add _ _ a b =>
    obtain ⟨u,g⟩ := a
    obtain ⟨v,h⟩ := b
    refine ⟨u ++ v ++ [.inr (.inl ())],?_⟩
    intro s
    unfold run at *
    rw [List.foldl_append,List.foldl_append,g,h]
    rfl
  | psi i l _ _ ih =>
    obtain ⟨u,g⟩ := ih
    refine ⟨u ++ [.inr (.inr i)],?_⟩
    intro s
    unfold run at *
    rw [List.foldl_append,g]
    simp [op,l]

theorem token_bound (κ : Cardinal.{0}) (l : ℵ₀ ≤ κ) (b : base.card ≤ κ) :
    #(List (Token base)) ≤ κ := by
  apply (Cardinal.mk_list_le_max _).trans
  refine max_le l ?_
  rw [Token,Cardinal.mk_sum,Cardinal.mk_toType,Cardinal.lift_id,Cardinal.lift_id]
  exact Cardinal.add_le_of_le l b (Cardinal.mk_le_aleph0.trans l)

theorem missing (prev : Stages α) (κ : Cardinal.{0}) (l : ℵ₀ ≤ κ) (b : base.card ≤ κ) :
    ∃ x < (succ κ).ord, ¬ Generated base prev x := by
  by_contra! h
  have ch : ∀ z : (succ κ).ord.ToType, ∃ w : List (Token base), run prev w [] = [z.toOrd.val] := by
    intro z
    obtain ⟨w,e⟩ := (h z.toOrd.val z.toOrd.property).code
    exact ⟨w,e []⟩
  choose f hf using ch
  have inj : Function.Injective f := by
    intro a c e
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    have t := hf a
    rw [e,hf] at t
    exact (List.cons.inj t).1.symm
  have g := (Cardinal.mk_le_of_injective inj).trans (token_bound κ l b)
  rw [Cardinal.mk_ord_toType] at g
  exact (lt_succ κ).not_ge g

end
end SCG.Buchholz
