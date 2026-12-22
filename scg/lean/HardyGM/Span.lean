import HardyGM.Unload
import HardyTier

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
open Queue
namespace CostCover

theorem span_state (g : CostCover D R γ M f) (b : Λ ≤ γ) (u : ∀ s, Hull Λ (P.names s) γ)
    {s : P.Pt} {l : List A} (L : List g.Obj) (h : g.cover.State s l L)
    (d : ℕ) (c : Short d γ) (t : j+2 ≤ d) (p : load g.size L ≤ 2^d) :
    Sized D R (fee γ j) M (fun x => f x + 4) s l
      (ψ j (γ + 1 + g.cover.value L)) (d+3) := by
  have w := Cover.pricedWindow b u h
  have a : Short d (g.cover.value L) := (score_cost (g := g) h.valid).more p
  have m := (c.add_one.add (a.more (Nat.le_succ _))).psi w.self (by omega)
  refine Sized.mk w.bound m ?_
  intro s' x e v r
  obtain ⟨N,q,y,j'⟩ := replace (g := g) h p e v r
  have t' : d ≤ max d (M s')+f x+1 := by omega
  refine ⟨_,(Cover.pricedWindow b u q).strict (add_lt_add_right y _),
    (span_state g b u N q _ (c.more t') (t.trans t') j').more ?_⟩
  omega
termination_by g.cover.value L
decreasing_by exact y

theorem span (g : CostCover D R γ M f) (b : Λ ≤ γ) (u : Shown P M γ d) (t : j+2 ≤ d)
    (init : ∀ s, ∃ L : List g.Obj, (∀ i ∈ L, g.valid s i) ∧
      (∀ s', P.ext s s' → ∀ x, D.on s' x → ∃ i ∈ L, g.takes i x) ∧
      load g.size L ≤ 2^(M s+d)) :
    Priced D R (fee γ j) M (d+3) (fun x => f x + 4) := by
  intro s
  obtain ⟨L,v,w,z⟩ := init s
  have h : g.cover.State s [] (order g.key L) := by
    refine ⟨sorted ..,fun i a => v _ (mem_sort.mp a),?_⟩
    intro s' p x h _
    obtain ⟨i,k,m⟩ := w s' p x h
    exact ⟨i,mem_sort.mpr k,m⟩
  have q := span_state g b u.ctrl _ h (M s+d) (u.short s) (by omega)
    ((sorted_load ..).le.trans z)
  exact ⟨_,ψ_small _ _,q.more (by omega)⟩

end CostCover
#print axioms CostCover.span

end
end SCG.Hardy
