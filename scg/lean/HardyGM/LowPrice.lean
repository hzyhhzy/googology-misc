import HardyGM.Fewer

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


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

def lines (n : ℕ) := 4*(n+1)+3

def lowFee (F : Fare) (v n m : ℕ) :=
  joinFee (nextFee F v (lines n)) (tower featureHeight m)

theorem low_margin (F : Fare) (v n m : ℕ) :
    (lowFee F v n m).margin = F.margin := rfl

theorem sheets_tame {V N : ℕ → ℕ} (v : Tame V) (n : Tame N) :
    Tame (fun p => sheets (V p) (N p)) :=
  (((Tame.const 6).mul v).add ((Tame.const 6).mul n)).add (Tame.const 1)

theorem tower_tame (h : ℕ) : Tame (tower h) := by
  induction h with
  | zero => exact Tame.var
  | succ _ ih => exact ih.exp

theorem low_uniform {F : ℕ → Fare} {V N M : ℕ → ℕ}
    (a : Costs.Uniform F) (v : Tame V) (n : Tame N) (m : Tame M) :
    Costs.Uniform (fun p => lowFee (F p) (V p) (N p) (M p)) :=
  let g := ((Tame.const 4).mul (n.add (Tame.const 1))).add (Tame.const 3)
  join_uniform (glue_uniform a g (sheets_tame v g)) ((tower_tame featureHeight).comp m)

variable [Nonempty α]

theorem low (cl : stable C) (cat : Catalogue χ (lines n) (tower featureHeight m))
    (ih : Local cap rot C M u₀ F (lines n) (sheets χ.Φ.V.ncard (lines n))) :
    Check ((kept C).filter (fun x => ¬Wide cap n x)) rot.flex M u₀
      (lowFee F χ.Φ.V.ncard n m) := by
  let W (x : ColouredPainting χ) (K : GM19.Drawing S) :=
    IsCrossLine χ.Φ x.Γ (lines n) K ∨ IsCutShape cap χ.Φ x.Γ (lines n) K
  have cost (x K) (g : W x K) :
      Check (target C K) rot.flex M u₀ (nextFee F χ.Φ.V.ncard (lines n)) := by
    rcases g with g|g
    · exact cross g ih
    exact shape g ih
  have d (x K) (g : W x K) :
      IsFeature χ.Φ K ∧ K.V.ncard+K.E.ncard ≤ lines n ∧ hits K x := by
    rcases g with g|g
    · exact ⟨g.feature,g.size,cross_hits g⟩
    exact ⟨g.feature,g.size,g.inter,g.two⟩
  refine fun {k Q} f => Check.sub (C := (kept C).filter (fun x => ∃ K, W x K))
    (C' := (kept C).filter (fun x => ¬Wide cap n x)) (R := rot.flex)
    (feature_price cl.kept cat W d cost) ?_ f
  intro t z L s x e
  refine ⟨e.1,?_⟩
  rcases not_wide cap e.2 with ⟨K,g⟩|⟨K,g⟩
  · exact ⟨K,.inl g⟩
  exact ⟨K,.inr ⟨g.feature,g.size.trans (by unfold lines;omega),g.inter,g.lines,g.two,g.form⟩⟩

end PaintCost
#print axioms PaintCost.low
#print axioms PaintCost.low_uniform
end
end SCG.Hardy
