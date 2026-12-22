import HardyGM.WidthNode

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

def widthRate (H : I → Patchwork Ω α β) (n : ℕ) (i : I) :=
  WidthCost.Code.rate n ((H i).G.edgeSet.ncard + Pieces.capacity (H i).G)

omit [Preorder Ω] [Infinite β] in
theorem widthRate_pos (H : I → Patchwork Ω α β) (n : ℕ) (i : I) : 0 < widthRate H n i := by
  unfold widthRate WidthCost.Code.rate
  omega

include tree in
theorem widthBody (v : Shown P M w.start c) (dim : j+K+1 ≤ w.top)
    (old : Posted w c Z (Stamped.rel (· ≤ ·)) M 0 charge)
    (a : Used D Z time L H charge) (rem : ∀ i, (H i).IsRemovable)
    (ll : ∀ i, 0 < L i) (n : ℕ) (sz : WidthCost.extra n ≤ c)
    (bd : ∀ i, ∀ x ∈ (T i).verts, (τ i x).vertexSet.ncard ≤ n) :
    Body D M w c (n+7) K time L (widthRate H n) H T τ := by
  intro r _ hi k lo Q q U W Y N f i m ch _ sub _ child _
  have l : k+1 ≤ w.top := by omega
  have z : Posted w c (Z.pull q) (Stamped.rel (· ≤ ·)) N i charge :=
    Posted.up (W := w) (c := c) (old.pull q m) (Nat.zero_le _)
  have p := Posted.sum (v.pull q m) (by omega) z ch
  have u := suitable tree (f := f) q a rem ll sub child
  have h : ∀ s x, (U.cut (valid T)).on s x → (basis tree x).core.G.vertexSet.ncard ≤ n := by
    intro s x _
    rw [(basis tree x).vertices tree]
    exact bd _ _ x.property
  have g := (code tree time).final (v.pull q m) l p u
    (fun x => demand_pos ll) n sz h (fun _ x _ => (basis tree x).edges tree)
  rw [show i+1+6+n = i+(n+7) by omega] at g
  refine g.represent (fun x y => x = y.val) ?_ ?_
  · intro s x h
    exact ⟨⟨x,(sub _ _ h).2⟩,h,rfl,le_rfl⟩
  rintro _ _ b c rfl rfl t
  exact t

end TreesOf
#print axioms TreesOf.widthBody
end
end SCG.Hardy
