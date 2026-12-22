import HardyGM.AtStation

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
open TreesOf
namespace Rotated
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable {rot : Motion Ω}

open Costs
variable {F : Fare} {orig : Origin P Ω} {cond : Prop} {C : Roster P (PartialPatchwork Ω α β)}
  {Y : Family P (Stamped Ω)} {cost : Stamped Ω → ℕ} {z : I → ℕ}


def treeGain (F : Fare) : Amplifier where
  val n := uniform_main.upper (max n ((single F).gain n))
  mono _ _ h := uniform_main.upper.mono (max_le_max h ((single F).gain.mono h))
  pos _ := uniform_main.upper.pos _
  tame := uniform_main.upper.tame.comp (Tame.var.max (single F).gain.tame)

def forest (F : Fare) (K : ℕ) : Fare where
  margin := K+(single F).margin+1
  steps := 2^K*((single F).steps+5)
  initial := higher (single F).initial (Amplifier.const (K+1) (by omega))
  gain := treeGain F

theorem tree_weight {X : RootedHypergraph α β} (f : Fare) (t : K ≤ n)
    (a : X.vertexSet.ncard ≤ n) (b : X.edgeSet.ncard ≤ n) :
    factor K (Pieces.capacity X) ((single f).gain n) ≤ treeGain f n := by
  let u := max n ((single f).gain n)
  have l : n ≤ u := le_max_left ..
  exact (factors (t.trans l) (size_bound (a.trans l) (b.trans l))
    (le_max_right ..)).trans (uniform_main.dominated u)

theorem forest_post (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (bound : ∀ x, (Grove.strata T τ).level x ≤ K)
    (cr : rot.Compatible (· ≤ ·)) (hz : cond → WellQuasiOrderedLE Ω)
    (nodes : cond → WellQuasiOrdered (Grove.sim (Grove.piece H T τ)))
    (o : Price orig rot C cond F) (h : Ready (forest F K) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c H D M i Y cost ((forest F K).initial w.top) time L z)
    (src : Carried orig (OrderIso.refl Ω).toOrderEmbedding H D M time L z)
    (has : ∀ s i, D.on s i → ∀ y, Station.Has (C.part (time i) (z i) (L i)) s H T τ ⟨i,y⟩) :
    Posted w c D (Records (rot.sim H) time) M (i+(forest F K).steps)
      (priceBy (forest F K) z L) := by
  let k := j+K+(single F).margin
  have l : k < w.top := by
    have u : j+(K+(single F).margin+1) ≤ w.top := h.room
    unfold k
    omega
  have big := h.start
  have seed : (single F).initial k ≤ w.fund c i k :=
    ((single F).initial.mono l.le).trans (((le_max_left ..).trans h.seed).trans (w.fund_ge ..))
  have dim : j+K ≤ k := Nat.le_add_right ..
  have init : (single F).initial k ≤ (forest F K).initial w.top :=
    ((single F).initial.mono l.le).trans (le_max_left ..)
  have sh := Lane.inner_seen h.seen h.start i k
  have a' : Budgeted (w.inner i k) (w.fund c i k) H D M 0 Y cost
      ((single F).initial k) time L z :=
    ⟨Lane.openAt l.le a.paid,a.used,a.pos,(shrink a init).size⟩
  have b := body tree cr hz nodes o sh (K := K) le_rfl
    ((Nat.add_le_add_right l.le 3).trans (big.trans (w.fund_ge ..))) seed (act.openAt l.le) a' src has
  have p : 0 < (forest F K).steps :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  refine Lane.closeAt l p ?_
  apply (bill tree bound a.pos (fun _ => (single F).gain.pos _) cr b sh dim).rename id
    (fun _ _ e => e)
  · intro s x d
    obtain ⟨t,u,v⟩ := a.size _ _ d
    have n : K+1 ≤ z x := (le_max_right ..).trans t
    exact Nat.mul_le_mul_right _ (tree_weight F (by omega : K ≤ z x) u v)
  exact fun _ _ _ _ _ r => r

end Rotated
#print axioms Rotated.forest_post
end
end SCG.Hardy
