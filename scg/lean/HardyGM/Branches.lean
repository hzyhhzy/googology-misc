import HardyGM.Sign
import HardyGM.Values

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


def earlier (time : I → ℕ) (H : I → Patchwork Ω α β)
    (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β) :=
  Records (Grove.sim (Grove.piece H T τ)) (fun x => time x.1)

theorem coherent (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)) (time : I → ℕ) :
    (Grove.strata T τ).gap (earlier time H T τ) := by
  intro x y z p e h
  rcases h with h|h
  · exact .inl (Grove.gap (R := Grove.sim (Grove.piece H T τ))
      (fun a b => Simulated.trans a b) (Grove.linked tree) p e h)
  obtain ⟨i,u,v,rfl,rfl,_⟩ := Grove.trace p le_rfl e.ge
  exact .inr h

def demand (T : ∀ i, RootedTree (ι i)) (L : I → ℕ) (f : Sigma ι → ℕ) (x : Sigma ι) :=
  max (L x.1) (((T x.1).children x.2).sup (fun y => f ⟨x.1,y⟩))

theorem demand_le {f : Sigma ι → ℕ} (a : L x.1 ≤ n)
    (b : ∀ y, Grove.Child T x y → f y ≤ n) : demand T L f x ≤ n :=
  max_le a (Finset.sup_le (fun _ h => b _ (Grove.Child.atTree h)))

theorem demand_child {x y : Sigma ι} (e : Grove.Child T x y) (f : Sigma ι → ℕ) (L : I → ℕ) :
    f y ≤ demand T L f x := by
  cases e with
  | @atTree i u v h =>
    exact (Finset.le_sup (f := fun y => f ⟨i,y⟩) h).trans (le_max_right ..)

def Body (D : Family P I) (M : P.Pt → ℕ) (w : Lane) (c d K : ℕ)
    (time L G : I → ℕ) (H : I → Patchwork Ω α β)
    (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β) : Prop :=
  ∀ r, 0 < r → r ≤ K → ∀ {k : ℕ}, k ≤ j+r → ∀ {Q : Frame k} (q : Base P Q)
    (U W Y : Family Q (Sigma ι)) (N : Q.Pt → ℕ) (f : Sigma ι → ℕ) (i : ℕ),
    (∀ s, M (q.atP s) ≤ N s) →
    Posted w c W (earlier time H T τ) N i f → Rooted Y (earlier time H T τ) N f →
    (∀ s x, U.on s x → (Grove.active D T).on (q.atP s) x) →
    (∀ s x, U.on s x → (Grove.strata T τ).level x = r) →
    (∀ s x, U.on s x → ∀ y, Grove.Child T x y → W.on s y) →
    (∀ s x, U.on s x → ∀ y, Grove.Child T x y → (Grove.strata T τ).level y = r → Y.on s y) →
    Posted w c U (earlier time H T τ) N (i+d) (fun x => G x.1*demand T L f x)

variable (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
  (bound : ∀ x, (Grove.strata T τ).level x ≤ K)

theorem child_index (e : Grove.Child T x y) : y.1 = x.1 := by cases e; rfl

def inherited (L : I → ℕ) (l : ∀ i, 0 < L i) :
    Flow ((catalogue tree).trim bound) where
  val x := L x.1
  pos _ := l _
  mono := by
    intro x y e
    change Grove.Child T ((catalogue tree).rep x) y at e
    have v : y.1 = ((catalogue tree).rep x).1 := child_index e
    rw [v,rep_index]

def represented (U : Family Q (Sigma ι)) : Family Q (Sigma ι) where
  on s y := ∃ x, U.on s x ∧ (catalogue tree).rep x = y
  grow := by
    rintro _ _ _ u ⟨x,e,rfl⟩
    exact ⟨_,U.grow u e,rfl⟩

end TreesOf

#print axioms TreesOf.coherent
#print axioms TreesOf.inherited

end
end SCG.Hardy
