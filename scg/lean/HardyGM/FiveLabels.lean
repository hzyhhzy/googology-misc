import HardyGM.Fixes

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

structure Covers (C : Roster P (ColouredPainting χ)) (hd : χ.IsDisjoint)
    (T : Roster P (Place χ)) (cap : IsCappedSurface S Shat)
    (x : ColouredPainting χ) (n B : ℕ) (ω : Set S → List α) (mask : Set S → Prop) : Prop where
  rep : Fixes C hd T (B+1) (repFlaw (cap := cap) (B+1))
  dist : ∀ a ≤ B, Fixes C hd T (a+1+1) (distanceFlaw (cap := cap) a)
  free : ∀ a ≤ B, Fixes C hd T (a+1) (freedomFlaw (cap := cap) a)
  side : ∀ t ∈ χ.Φ.longSides, Fixes C hd T (((ω t).length+1)*(n/2))
    (sideFlaw (cap := cap) t (n/2) (ω t))
  inside : ∀ e ∈ x.Γ.E, GM19.Painting.IsInternal e →
    Fixes C hd T (4*n*5^(2*x.Γ.E.ncard)+3)
      (fun d : TangleDatum cap χ => mask e ∧ internalFlaw x.Γ.E.ncard n (tilde e).ncard (x.φ e) d)

abbrev Kinds (x : ColouredPainting χ) (B : ℕ) :=
  Unit ⊕ Fin (B+1) ⊕ Fin (B+1) ⊕ χ.Φ.longSides ⊕ internalEdges x

def costs (t v B : ℕ) := 1+2*(B+1)+v+t

theorem kinds_le (x : ColouredPainting χ) (B : ℕ) :
    Nat.card (Kinds x B) ≤ costs x.Γ.E.ncard χ.Φ.V.ncard B := by
  have : Finite χ.Φ.longSides := χ.Φ.finite_longSides.to_subtype
  have a : (internalEdges x).ncard ≤ x.Γ.E.ncard :=
    ncard_le_ncard (fun _ e => e.1) x.Γ.finite_edges
  have u := (perimeter χ.isSurface χ.Φ).2.2
  unfold Kinds costs
  simp only [Nat.card_sum,Nat.card_fin,show Nat.card Unit = 1 by simp,Nat.card_coe_set_eq]
  omega

omit [T2Space S] [T2Space Shat] in
theorem Fixes.label {J : Type} {U : J → Roster P (Place χ)} (i : J)
    (a : Fixes C hd (U i) θ test) : Fixes C hd (joined U) θ test := by
  intro t z L s d u p
  obtain ⟨k,v,e⟩ := a t z L s d u p
  exact ⟨k,v,i,e⟩

theorem Five.combine (h : Five rot C hd M u₀ F cap x n B ω mask) :
    ∃ T, ReadyPlaces rot T M u₀ (joinFee F (costs x.Γ.E.ncard χ.Φ.V.ncard B)) ∧
      Covers C hd T cap x n B ω mask := by
  obtain ⟨A,v,a⟩ := h.rep
  choose D d d' using fun i : Fin (B+1) => h.dist i (Nat.le_of_lt_succ i.isLt)
  choose G g g' using fun i : Fin (B+1) => h.free i (Nat.le_of_lt_succ i.isLt)
  choose R r r' using fun i : χ.Φ.longSides => h.side i.val i.property
  choose E e e' using fun i : internalEdges x => h.inside i.val i.property.1 i.property.2
  have : Finite χ.Φ.longSides := χ.Φ.finite_longSides.to_subtype
  let U : Kinds x B → Roster P (Place χ) :=
    Sum.elim (fun _ => A) (Sum.elim D (Sum.elim G (Sum.elim R E)))
  have u : ∀ i, ReadyPlaces rot (U i) M u₀ F := by
    rintro (_|i|i|i|i)
    · exact v
    · exact d i
    · exact g i
    · exact r i
    exact e i
  refine ⟨joined U,ReadyPlaces.join (kinds_le x B) u,?_,?_,?_,?_,?_⟩
  · exact Fixes.label (U := U) (.inl ()) a
  · intro i m
    let k : Fin (B+1) := ⟨i,Nat.lt_succ_of_le m⟩
    exact Fixes.label (U := U) (.inr (.inl k)) (d' k)
  · intro i m
    let k : Fin (B+1) := ⟨i,Nat.lt_succ_of_le m⟩
    exact Fixes.label (U := U) (.inr (.inr (.inl k))) (g' k)
  · intro i t
    exact Fixes.label (U := U) (.inr (.inr (.inr (.inl ⟨i,t⟩)))) (r' _)
  intro i t m
  exact Fixes.label (U := U) (.inr (.inr (.inr (.inr ⟨i,t,m⟩)))) (e' _)

end PaintCost
#print axioms PaintCost.Five.combine
end
end SCG.Hardy
