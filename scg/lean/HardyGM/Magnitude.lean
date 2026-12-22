import HardyGM.NodeStep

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

variable {tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)}
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


theorem height_mono (l : n ≤ d) (e : i ≤ k) :
    Tariff.heightBound n i ≤ Tariff.heightBound d k := by
  have b : Tariff.heightBound n i ≤ Tariff.heightBound d i := by
    clear e
    induction i with
    | zero => exact le_refl 1
    | succ i ih => exact Tariff.next_mono l ih
  refine b.trans ((show Monotone (Tariff.heightBound d) from ?_) e)
  apply monotone_nat_of_le_succ
  intro x
  let u := Tariff.heightBound d x
  have h : 0 < (3*d+d*(2*(u*7))+10)^(d+1) := Nat.pow_pos (by omega)
  exact (show u ≤ 2*(u*7) by omega).trans (Nat.le_mul_of_pos_right _ h)

def space (n : ℕ) := 2^(n+n+n*n)
def bulk (n : ℕ) := max n ((space n+1)^(n+1))

def main (n : ℕ) := Tariff.heightBound (bulk n) n

theorem factors (l : K ≤ n) (a : d ≤ space n) (u : c ≤ n) : factor K d c ≤ main n := by
  have t := (Nat.pow_le_pow_left (Nat.add_le_add_right a 1) (K+1)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right l 1))
  exact height_mono (max_le_max u t) l

theorem overhead (l : K ≤ n) (a : d ≤ n) (u : c ≤ n) (z : w.top ≤ n) :
    firstCost w c d K ≤ (n+n+32+2^n*(n+5))^2 :=
  Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add u z) 32)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) (Nat.add_le_add_right a 5))) _

theorem uniform_main : Tame main := by
  have a : Tame space := ((Tame.var.add Tame.var).add (Tame.var.mul Tame.var)).exp
  have b : Tame bulk := Tame.var.max ((a.add (Tame.const 1)).pow (Tame.var.add (Tame.const 1)))
  exact ((Tariff.uniform Tame.var).comp b).of_le (fun n => height_mono le_rfl (le_max_left ..))

def charge (n : ℕ) := max (main n) ((n+n+32+2^n*(n+5))^2)

theorem tame : Tame charge :=
  uniform_main.max ((((Tame.var.add Tame.var).add (Tame.const 32)).add
    (Tame.var.exp.mul (Tame.var.add (Tame.const 5)))).pow (Tame.const 2))

theorem size_bound {X : RootedHypergraph α β}
    (u : X.vertexSet.ncard ≤ n) (v : X.edgeSet.ncard ≤ n) :
    Pieces.capacity X ≤ space n :=
  Nat.pow_le_pow_right (by decide) (Nat.add_le_add (Nat.add_le_add u v) (Nat.mul_le_mul u u))

theorem billed (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (bound : ∀ x, (Grove.strata T τ).level x ≤ K)
    (ll : ∀ i, 0 < L i) (gg : ∀ i, 0 < G i)
    (b : Body D M w c d K time L G H T τ)
    (v : Shown P M w.start c) (dim : j+K ≤ w.top)
    (a : d ≤ n) (u : c ≤ n) (z : w.top ≤ n)
    (wgt : I → ℕ) (m : ∀ s i, D.on s i →
      n ≤ wgt i ∧ G i ≤ wgt i ∧ (H i).G.vertexSet.ncard ≤ wgt i ∧
        (H i).G.edgeSet.ncard ≤ wgt i) :
    Priced D (Records (Grove.sim H) time) (w.start + κo (w.top+4)) M
      (charge n) (fun x => charge (wgt x)*L x) := by
  have e : K ≤ n := by omega
  refine ((bill (tree := tree) bound ll gg b v dim).enlarge le_rfl
    ((overhead e a u z).trans (le_max_right ..))).rename id (fun _ _ h => h) ?_
      (fun _ _ _ _ _ h => h)
  intro s i h
  obtain ⟨r,g,a,b⟩ := m s i h
  exact Nat.mul_le_mul_right _ ((factors (e.trans r) (size_bound a b) g).trans (le_max_left ..))

end TreesOf

#print axioms TreesOf.tame
#print axioms TreesOf.billed

end
end SCG.Hardy
