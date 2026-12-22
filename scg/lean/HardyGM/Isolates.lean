import HardyGM.FiveLabels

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

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}
-- Adapted from GraphMinor/GM19/Section15b.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

theorem Covers.settle {t z L : ℕ} {y : ColouredPainting χ}
    (h : Covers C hd T cap x n B ω mask)
    (hn : 8 ≤ n) (he : Even n)
    (hw : ∀ side ∈ χ.Φ.longSides, IsBorderLabels x side (ω side))
    (hb : B = 5 ^ (2*x.Γ.E.ncard+2)*n)
    (p : (C.part t z L).on s y) (v : Wide cap B y)
    (fail : ∀ d : TangleDatum cap χ, (C.part t z L).on s d.P → missedWith cap (offends x n mask) n ω d) :
    Settled cap hd (T.part t z L) (B+1) s y := by
  obtain ⟨r,q,l⟩ := v
  let tb := (nonempty_tieBreaker r).some
  refine ⟨r,tb,?_⟩
  intro o u a b
  let d : TangleDatum cap χ := ⟨y,r,tb,o,u,a⟩
  suffices ∃ A : RootedLocation d.P.Γ, A.Isolates d.tb (B+1) d.ord d.𝒯 ∧
      (T.part t z L).on s ⟨hd,d.P,A⟩ by
    obtain ⟨A,m,w⟩ := this
    exact ⟨A,w,m⟩
  let U : Set (Place χ) := {v | (T.part t z L).on s v}
  let R : ℕ → Set (Place χ) := fun i => if i ≤ B then U else univ
  have sub : ∀ i ≤ B, R i ⊆ U := by intro i g; simp [R,g]
  refine isolate_with (offends x n mask) hd hn he hw hb (𝒮 := {v | (C.part t z L).on s v})
    (𝒞₁ := U) (𝒞₂ := R) (𝒞₃ := R) (𝒞₄ := U) (𝒞₅ := U) (𝒞 := U)
    (fun v m k i f g => h.rep _ _ _ _ v m ⟨k,i,f,g⟩) ?_ ?_
    (fun v m => h.side v m _ _ _ _) ?_
    subset_rfl sub sub subset_rfl subset_rfl d p q l b (fail d p)
  · intro i v m g
    by_cases u : i ≤ B
    · simp only [R,u,ite_true]
      exact h.dist i u _ _ _ _ v m g
    obtain ⟨A,a⟩ := blank v (i+1) g.1
    exact ⟨A,a,by simp [R,u]⟩
  · intro i v m g
    by_cases u : i ≤ B
    · simp only [R,u,ite_true]
      exact h.free i u _ _ _ _ v m g
    obtain ⟨A,a⟩ := blank v i g.1
    exact ⟨A,a,by simp [R,u]⟩
  rintro v m i j k ⟨e,w,o,f,p⟩
  rw [hb] at i j k
  exact h.inside e w o _ _ _ _ v m ⟨f,i,j,k,p⟩

end PaintCost
#print axioms PaintCost.Covers.settle

end
end SCG.Hardy
