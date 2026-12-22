import HardyGM.Link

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


variable (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)) [Infinite β]
  {Z : Family P (Stamped Ω)} {charge : Stamped Ω → ℕ}

def valid (T : ∀ i, RootedTree (ι i)) (x : Sigma ι) := x.2 ∈ (T x.1).verts

def basis (z : Subtype (valid T)) := Hub.mkAt (x := z.val) tree z.property

def code (time : I → ℕ) :
    WidthCost.Code (fun z : Subtype (valid T) => (basis tree z).core)
      (fun z => time z.val.1) (onCut (Grove.sim (Grove.piece H T τ)) (valid T))
      (Hub.Matching H T τ time) where
  label z := (basis tree z).label time
  le _ _ h _ _ p := (Hub.links tree h _ _ p).1
  back _ _ h _ _ r p := Hub.glue tree h r p

def Used (D : Family P I) (Z : Family P (Stamped Ω)) (time L : I → ℕ)
    (H : I → Patchwork Ω α β) (charge : Stamped Ω → ℕ) :=
  ∀ s i, D.on s i → ∀ e ∈ (H i).G.edgeSet,
    Z.on s (time i,(H i).φ e) ∧ charge (time i,(H i).φ e) ≤ L i

theorem demand_pos (pos : ∀ i, 0 < L i) {f : Sigma ι → ℕ} {x : Sigma ι} :
    0 < demand T L f x := (pos _).trans_le (le_max_left ..)

theorem suitable {U W : Family Q (Sigma ι)} {f : Sigma ι → ℕ} (q : Base P Q)
    (a : Used D Z time L H charge) (rem : ∀ i, (H i).IsRemovable)
    (ll : ∀ i, 0 < L i)
    (sub : ∀ s x, U.on s x → (Grove.active D T).on (q.atP s) x)
    (child : ∀ s x, U.on s x → ∀ y, Grove.Child T x y → W.on s y) :
    (code tree time).Good (U.cut (valid T)) ((Z.pull q).sum W) (sumPrice charge f)
      (fun z => 6*demand T L f z.val) := by
  intro s z m
  let b := basis tree z
  refine ⟨b.removable tree (rem _),?_⟩
  intro e
  have pos : 0 < demand T L f z.val := demand_pos ll
  suffices ∀ e u, b.Tag time e u → ((Z.pull q).sum W).on s u ∧
      sumPrice charge f u ≤ 6*demand T L f z.val from
    this _ _ (b.tag time e)
  intro e u h
  cases h with
  | keep e h =>
    obtain ⟨d,r⟩ := a _ _ (sub _ _ m).1 e (b.old tree h)
    refine ⟨d,?_⟩
    change charge _ + 5 ≤ _
    have k : L z.val.1 ≤ demand T L f z.val := le_max_left ..
    omega
  | next y h =>
    have r : Grove.Child T z.val ⟨z.val.1,y⟩ := Grove.Child.atTree h
    refine ⟨child _ _ m _ r,?_⟩
    change f ⟨z.val.1,y⟩ + 5 ≤ _
    have k := demand_child r f L
    omega

end TreesOf

#print axioms TreesOf.code
#print axioms TreesOf.suitable
end
end SCG.Hardy
