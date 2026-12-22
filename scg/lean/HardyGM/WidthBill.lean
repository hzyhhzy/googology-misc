import HardyGM.WidthBody
import GM.BoundedTree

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

theorem monotone_rate (a : c ≤ d) (b : n ≤ m) :
    WidthCost.Code.rate c n ≤ WidthCost.Code.rate d m :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) b) (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _)) _)
    (Nat.mul_le_mul_left _ a)

def wholePurse (n : ℕ) := max n (WidthCost.Code.rate n (n + space n))
def wholeBill (n : ℕ) := charge (wholePurse n)

theorem wholeBill_tame : Tame wholeBill :=
  tame.comp (Tame.var.max (WidthCost.Code.tame Tame.var (Tame.var.add
    ((Tame.var.add Tame.var).add (Tame.var.mul Tame.var)).exp)))

theorem width (v : Shown P M w.start c) (dim : j+(m+1+2)+1 ≤ w.top)
    (old : Posted w c Z (Stamped.rel (· ≤ ·)) M 0 cost)
    (a : Used D Z time L H cost) (rem : ∀ i, (H i).IsRemovable)
    (ll : ∀ i, 0 < L i) (sz : WidthCost.extra (m+1) ≤ c)
    (rob : ∀ i, (H i).IsRobust) (small : ∀ i, TreeWidthLE (H i).G m)
    (first : m+1+7 ≤ n) (u : c ≤ n) (z : w.top ≤ n)
    (wgt : I → ℕ) (p : ∀ s i, D.on s i →
      n ≤ wgt i ∧ (H i).G.vertexSet.ncard ≤ wgt i ∧ (H i).G.edgeSet.ncard ≤ wgt i) :
    Priced D (Records (Grove.sim H) time) (w.start + κo (w.top+4)) M
      (charge n) (fun x => wholeBill (wgt x)*L x) := by
  choose T τ tree bd using fun i => Grove.link_width (H i) (rob i) (small i)
  have r : ∀ i, ∀ x ∈ (T i).edges, Grove.order T τ i x ≤ m+1 := by
    intro i x e
    rw [Grove.order,(tree i).isTreeDecomposition.edgeOrder_eq_length_roots e,
      ← RootedHypergraph.ncard_rootSet]
    exact (Set.ncard_le_ncard (s := (τ i x).rootSet) (fun _ h => (τ i x).roots_subset _ h)
      (τ i x).vertexSet_finite).trans (bd i x ((T i).edges_subset_verts e))
  have b := widthBody tree v dim old a rem ll _ sz bd
  refine billed tree (fun x => Grove.height_le r x.1 x.2) ll (widthRate_pos H _) b
    v (by omega) first u z (fun i => wholePurse (wgt i)) ?_
  intro s i h
  obtain ⟨l,b,e⟩ := p s i h
  exact ⟨l.trans (le_max_left ..),(monotone_rate (by omega : m+1 ≤ wgt i)
      (Nat.add_le_add e (size_bound b e))).trans (le_max_right ..),
    b.trans (le_max_left ..),e.trans (le_max_left ..)⟩

end TreesOf
#print axioms TreesOf.wholeBill_tame
#print axioms TreesOf.width
end
end SCG.Hardy
