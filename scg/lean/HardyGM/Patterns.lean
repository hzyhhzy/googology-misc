import HardyGM.Roster
import GM.PivotTangles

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


def patterns (θ : ℕ) := 2^(2^(θ*θ))

theorem patterns_tame : Tame patterns :=
  (Tame.var.mul Tame.var).exp.exp

theorem card (θ : ℕ) : Nat.card (patternBox θ) = patterns θ := by
  have a : (Set.Iio θ).ncard = θ := by
    rw [show Set.Iio θ = (Finset.range θ : Set ℕ) from Set.ext fun x => Finset.mem_range.symm]
    simp
  rw [Nat.card_coe_set_eq]
  change (𝒫 (𝒫 (Set.Iio θ ×ˢ Set.Iio θ))).ncard = _
  have u := (Set.finite_Iio θ).prod (Set.finite_Iio θ)
  rw [Set.ncard_powerset _ u.powerset,Set.ncard_powerset _ u,Set.ncard_prod,a]
  rfl

def marks (Z : Family P (Stamped Φ)) (θ : ℕ) : Family P (Stamped (Φ × Mark)) where
  on s x := Z.on s (x.1,x.2.1) ∧ x.2.2 ∈ patternBox θ
  grow e h := ⟨Z.grow e h.1,h.2⟩

def markCost (cost : Stamped Φ → ℕ) (x : Stamped (Φ × Mark)) :=
  cost (x.1,x.2.1)+12

theorem tags (v : Shown P M w.start c) (l : j ≤ w.top) (t : patterns θ ≤ c)
    (p : Posted w c Z (Stamped.rel (· ≤ ·)) M i cost) :
    Posted w c (marks Z θ) (Stamped.rel (taggedOrder Φ θ).le) M (i+2) (markCost cost) := by
  let _ := (finite_patternBox θ).fintype
  have a := Posted.finite (i := i) v l
    (show Fintype.card (patternBox θ) ≤ c from by rw [← Nat.card_eq_fintype_card,card];exact t)
    (allOf P (patternBox θ)) Eq (fun _ => rfl)
  have b := Posted.product v l (Posted.up p (Nat.le_succ i)) a
  refine b.represent (fun x y => (x.1,x.2.1) = y.1 ∧ x.2.2 = y.2.val) ?_ ?_
  · intro s x h
    refine ⟨((x.1,x.2.1),⟨x.2.2,h.2⟩),⟨h.1,trivial⟩,⟨rfl,rfl⟩,?_⟩
    change max (cost (x.1,x.2.1)) 4+8 ≤ cost (x.1,x.2.1)+12
    omega
  rintro x y u v ⟨r,t⟩ ⟨g,m⟩ ⟨a,b⟩
  rw [← r,← g] at a
  exact Stamped.intro fun h => ⟨Stamped.value a h, t.trans ((congrArg Subtype.val b).trans m.symm)⟩

end PaintCost
#print axioms PaintCost.tags
end
end SCG.Hardy
