import HardyGM.Terms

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
namespace TreesOf
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable [Infinite β]
  {Z : Family P (Stamped Ω)} {cost : Stamped Ω → ℕ} {m : ℕ}

variable {z : I → ℕ}

theorem width_inside (v : Shown P M w.start c) (dim : j+(m+1+2)+1 ≤ w.top)
    (a : Budgeted w c H D M 0 Z cost (m+8) time L z) (sz : WidthCost.extra (m+1) ≤ c)
    (rob : ∀ i, (H i).IsRobust) (small : ∀ i, TreeWidthLE (H i).G m) :
    Priced D (Records (Grove.sim H) time) (w.start + κo (w.top+4)) M
      (w.setup c (overheadAt m)) (fun x => wholeBill_tame.upper (z x)*L x) := by
  choose T τ tree bd using fun i => Grove.link_width (H i) (rob i) (small i)
  have r : ∀ i, ∀ x ∈ (T i).edges, Grove.order T τ i x ≤ m+1 := by
    intro i x e
    rw [Grove.order,(tree i).isTreeDecomposition.edgeOrder_eq_length_roots e,
      ← RootedHypergraph.ncard_rootSet]
    exact (Set.ncard_le_ncard (s := (τ i x).rootSet) (fun _ h => (τ i x).roots_subset _ h)
      (τ i x).vertexSet_finite).trans (bd i x ((T i).edges_subset_verts e))
  have b := widthBody tree v dim a.paid a.used (fun x => (rob x).isRemovable) a.pos _ sz bd
  have u := bill (tree := tree) (fun x => Grove.height_le r x.1 x.2) a.pos
    (widthRate_pos H _) b v (by omega)
  exact u.rename id (fun _ _ e => e)
    (fun s x h => Nat.mul_le_mul_right _ (rate_bounded (a.size s x h))) (fun _ _ _ _ _ t => t)

theorem width_post (v : Shown P M w.start c) (dim : j+m+5 ≤ w.top) (big : w.top+3 ≤ c)
    (a : Budgeted w c H D M i Z cost (m+8) time L z) (sz : WidthCost.extra (m+1) ≤ c)
    (rob : ∀ s x, D.on s x → (H x).IsRobust)
    (small : ∀ s x, D.on s x → TreeWidthLE (H x).G m) :
    Posted w c D (Records (Grove.sim H) time) M (i+overheadAt m)
      (fun x => wholeBill_tame.upper (z x)*L x) := by
  let k := j+m+4
  have l : k < w.top := by unfold k;omega
  have h : 0 < overheadAt m := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  refine Lane.closeAt l h (Priced.all_index ?_)
  let I' := Subtype (usedIndex D)
  let U := D.cut (usedIndex D)
  let V := w.inner i k
  have b : Budgeted V (w.fund c i k) (fun x : I' => H x.val) U M 0 Z cost (m+8)
      (fun x => time x.val) (fun x => L x.val) (fun x => z x.val) :=
    ⟨Lane.openAt l.le a.paid,fun s x => a.used s x.val,fun x => a.pos _,
      fun s x => a.size s x.val⟩
  exact width_inside (Lane.inner_seen v big i k) (by change _ ≤ j+m+4;omega) b
    (sz.trans (w.fund_ge ..)) (fun x => rob _ _ x.property.choose_spec)
    (fun x => small _ _ x.property.choose_spec)

end TreesOf
#print axioms TreesOf.width_post
end
end SCG.Hardy
