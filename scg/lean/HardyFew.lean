import HardyTags
import SCGFourBound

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

open Graph Upper.CutNode
variable {p i : ℕ} {b : Allowance} {L : Envelope} {C : Profile}
  {W Y : Family P (CutNode p)}

abbrev Tally (I : Type) := Socket I → Socket I → Prop

def reserveTags := 5 + tagNum (Tally Bool) +
  Finset.univ.sup (fun n : Fin 5 => tagNum (Tally (Fin n.val)))

theorem reserveTags_le (t : reserveTags ≤ b.tags) : 5 ≤ b.tags :=
  le_trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) t

theorem reserveTags_bool (t : reserveTags ≤ b.tags) : tagNum (Tally Bool) ≤ b.tags :=
  le_trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) t

theorem reserveTags_fin (t : reserveTags ≤ b.tags) (u : n ≤ 4) :
    tagNum (Tally (Fin n)) ≤ b.tags := by
  apply le_trans _ t
  unfold reserveTags
  apply le_trans _ (Nat.le_add_left ..)
  exact Finset.le_sup (f := fun n : Fin 5 => tagNum (Tally (Fin n.val)))
    (Finset.mem_univ (⟨n,Nat.lt_succ_of_le u⟩ : Fin 5))

theorem few_width (dim : j ≤ b.limit) (tags : reserveTags ≤ b.tags) (u : n ≤ 4)
    (a : A → CutNode p) (d : ∀ x, Scheme (a x) n)
    (w : AtStage W CutNode.rel M b i (chargeAt CutNode.size L))
    (z : ∀ s x, D.on s x → (a x).width = r)
    (v : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → W.on s y) :
    AtStage D (compareUsing a) M b (i+6) (fun x => 10000*L (a x).size) := by
  refine AtStage.tagged (f := fun x => L (a x).size) dim (by rw [Fintype.card_fin];exact u)
    (le_trans (by decide : 4 ≤ 5) (reserveTags_le tags)) (reserveTags_fin tags u)
    w (fun x => (d x).table) (fun x => (d x).atSlot) ?_ (fun _ => L.pos _) ?_ ?_
  · exact fun s x h i => v s x h _ ((d x).plan.edge i)
  · exact fun _ x _ i => L.mono (show ((d x).atSlot i).size + 1 ≤ (a x).size from
      ((d x).plan.edge i).1)
  exact fun s x y h k v => (d x).fits (d y) v ((z s x h).trans (z s y k).symm)

theorem few_cells (dim : j ≤ b.limit) (tags : reserveTags ≤ b.tags)
    (a : A → CutNode p) (d : ∀ x, Plan (a x)) (u : ∀ x, (d x).n ≤ 4)
    (w : AtStage W CutNode.rel M b i (chargeAt CutNode.size L))
    (z : ∀ s x, D.on s x → (a x).width = r)
    (v : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → W.on s y) :
    AtStage D (compareUsing a) M b (i+7) (fun x => 10000*L (a x).size+5) := by
  let f := fun x => (⟨(d x).n,Nat.lt_succ_of_le (u x)⟩ : Fin 5)
  apply AtStage.byClass (f := fun x => 10000*L (a x).size) dim
    (by rw [Fintype.card_fin];exact reserveTags_le tags) f
  intro l
  let B := {x : A // f x = l}
  let q : ∀ x : B, Scheme (a x.val) l.val :=
    fun x => (d x.val).scheme (congrArg Fin.val x.property)
  exact few_width (D := D.cut (fun x => f x = l)) dim tags (Nat.le_of_lt_succ l.isLt)
    (fun x : B => a x.val) q w (fun s x => z s x.val) (fun s x => v s x.val)

#print axioms few_cells

end
end SCG.Hardy
