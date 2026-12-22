import HardyGM.Rotund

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Roster P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


open Rotated
variable {F G : Fare} {orig : Origin P Ω} [Infinite β] {θ : ℕ}

def lightFee (θ : ℕ) := narrowFee (3*θ+1)
def broadFee (F : Fare) (θ : ℕ) := joined F (lightFee θ)
def deepFee (F : Fare) (θ : ℕ) := rotundRate (broadFee F θ) (3*θ+2)
def tangleFee (F : Fare) (θ : ℕ) := choice (deepFee F θ) (lightFee θ)

theorem Price.broad (p : Price orig U C cond F) (θ : ℕ) :
    Price orig U (C.broaden θ) cond (broadFee F θ) :=
  Price.enlarge (Price.sub (C₁ := C.filter (GMT.Short θ)) p (fun _ _ _ _ _ d => d.1))
    (width U orig (3*θ+1) cond)
    (fun _ => (theorem_6_2_proof (3*θ+1)).mono (by rintro _ ⟨_,g⟩; exact g))

theorem deep (p : 1 ≤ θ)
    (cr : U.Compatible (· ≤ ·)) (hz : cond → WellQuasiOrderedLE Ω)
    (wb : cond → WellBehaved (support C.all)) (o : Price orig U C cond F)
    (h : Ready (deepFee F θ) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c H D M i Z cost ((deepFee F θ).initial w.top) time L z)
    (src : Carried orig (OrderIso.refl Ω).toOrderEmbedding H D M time L z)
    (root : ∀ s x, D.on s x → IsRootless (H x))
    (rob : ∀ s x, D.on s x → (H x).IsRobust)
    (big : ∀ s x, D.on s x → large θ (H x))
    (iso : ∀ s x, D.on s x → GMT.isolated (C.part (time x) (z x) (L x)) θ s (H x)) :
    Posted w c D (Records (U.sim H) time) M (i+(deepFee F θ).steps)
      (priceBy (deepFee F θ) z L) := by
  let A : Family P (ChosenTree H) := {
    on s t := (plans D H (broaden (C.part (time t.key) (z t.key) (L t.key)) θ)).on s t
    grow := by
      intro s u t e h
      exact (plans D H (broaden (C.part (time t.key) (z t.key) (L t.key)) θ)).grow e h }
  let J := Subtype (usedIndex A)
  let Y := A.cut (usedIndex A)
  let k := fun x : J => x.val.key
  let R := H ∘ k
  have b : Budgeted w c R Y M i Z cost ((deepFee F θ).initial w.top)
      (time ∘ k) (L ∘ k) (z ∘ k) :=
    picked a (fun _ _ u => u.1) (fun _ => rfl)
  have q := Rotated.rotund (ι := fun x : J => Fin x.val.n)
    (S := fun x => x.val.S) (σ := fun x => x.val.σ) (H := R) (D := Y)
    (fun x => x.property) cr hz (fun m => wb_broaden (wb m) θ)
    (o.broad θ) h act b (src.pick (Y := Y) (p := k) (R' := R) (fun _ _ u => u.1) (fun _ => rfl))
    broad_roots
    (fun x => root _ _ x.property.choose_spec.1) (fun x => rob _ _ x.property.choose_spec.1)
    (fun x => x.val.td) (fun x => x.val.rot) (fun x => x.val.proper) (fun _ _ g => g.2)
  refine projects (p := k) (Y := Y) (R' := R) (fun _ => rfl) ?_ q
  intro s x u
  obtain ⟨t,r,m⟩ := choose_tree p x u (root _ _ u) (rob _ _ u) (big _ _ u) (iso _ _ u)
  have r : A.on s t := by
    change (plans D H (broaden (C.part (time t.key) (z t.key) (L t.key)) θ)).on s t
    rw [m]
    exact r
  exact ⟨⟨t,⟨s,r⟩⟩,r,m⟩

theorem light (p : 1 ≤ θ) (U : Motion Ω)
    (h : Ready (lightFee θ) P M w c)
    (a : Budgeted w c H D M i Z cost ((lightFee θ).initial w.top) time L z)
    (root : ∀ s x, D.on s x → IsRootless (H x))
    (rob : ∀ s x, D.on s x → (H x).IsRobust)
    (small : ∀ s x, D.on s x → ¬large θ (H x)) :
    Posted w c D (Records (U.sim H) time) M (i+(lightFee θ).steps)
      (priceBy (lightFee θ) z L) := by
  let m := 3*θ+1
  have l : WidthCost.extra (m+1)+m+8 ≤ c := h.seed
  have t : m+8 ≤ (lightFee θ).initial w.top := by
    change m+8 ≤ WidthCost.extra (m+1)+m+8
    omega
  have g := width_post h.seen (m := m) (by rw [Nat.add_assoc];exact h.room) h.start
    (shrink a t) (by omega) rob (fun s x d => width_of_small (small s x d) p (root s x d))
  exact g.rename id (fun _ _ e => e) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ e => Or.imp (fun a => U.of_sim a) id e)

theorem tangles (p : 1 ≤ θ)
    (cr : U.Compatible (· ≤ ·)) (hz : cond → WellQuasiOrderedLE Ω)
    (wb : cond → WellBehaved (support C.all)) (o : Price orig U C cond F)
    (h : Ready (tangleFee F θ) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c H D M i Z cost ((tangleFee F θ).initial w.top) time L z)
    (src : Carried orig (OrderIso.refl Ω).toOrderEmbedding H D M time L z)
    (root : ∀ s x, D.on s x → IsRootless (H x))
    (rob : ∀ s x, D.on s x → (H x).IsRobust)
    (iso : ∀ s x, D.on s x → GMT.isolated (C.part (time x) (z x) (L x)) θ s (H x)) :
    Posted w c D (Records (U.sim H) time) M (i+(tangleFee F θ).steps)
      (priceBy (tangleFee F θ) z L) := by
  let A := D.subset (fun x => large θ (H x))
  let B := D.subset (fun x => ¬large θ (H x))
  have a₁ : Budgeted w c H A M i Z cost ((deepFee F θ).initial w.top) time L z :=
    ⟨a.paid,fun s x t => a.used s x t.1,a.pos,fun s x t => (shrink a (le_max_left ..)).size s x t.1⟩
  have a₂ : Budgeted w c H B M i Z cost ((lightFee θ).initial w.top) time L z :=
    ⟨a.paid,fun s x t => a.used s x t.1,a.pos,fun s x t => (shrink a (le_max_right ..)).size s x t.1⟩
  refine alternatives h (deep p cr hz wb o (left_ready h) act a₁ (src.sub (fun _ _ u => u.1))
      (fun s x d => root s x d.1) (fun s x d => rob s x d.1) (fun _ _ d => d.2)
      (fun s x d => iso s x d.1))
    (light p U (right_ready h) a₂ (fun s x d => root s x d.1)
      (fun s x d => rob s x d.1) (fun _ _ d => d.2)) ?_ a.pos
  exact fun _ x d => Or.imp (fun u => ⟨d,u⟩) (fun u => ⟨d,u⟩) (Classical.em _)

end Costs
#print axioms Costs.tangles
end
end SCG.Hardy
