import HardyGM.Isolates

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

def Supply (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ) (u₀ : Credit) :=
  ∃ (Y : Family P (Stamped α)) (value : Stamped α → ℕ),
    Priced Y (Stamped.rel χ.unionLE) u₀.rank M u₀.reserve value ∧
    ∀ t z L s x, (C.part t z L).on s x → ∀ e ∈ x.Γ.E,
      Y.on s (t,x.φ e) ∧ value (t,x.φ e) ≤ L

variable {C' : Roster P (ColouredPainting χ)}

omit [T2Space S] [T2Space Shat] in
theorem Supply.sub (h : Supply C M u₀)
    (a : ∀ t z L s x, (C'.part t z L).on s x → (C.part t z L).on s x) :
    Supply C' M u₀ := by
  obtain ⟨Y,v,p,g⟩ := h
  exact ⟨Y,v,p,fun _ _ _ _ _ b => g _ _ _ _ _ (a _ _ _ _ _ b)⟩

omit [T2Space S] [T2Space Shat] in
theorem Supply.pull (h : Supply C M u₀) (f : Base P Q)
    (a : ∀ s, M (f.atP s) ≤ N s) : Supply (C.pull f) N u₀ := by
  obtain ⟨Y,v,p,g⟩ := h
  exact ⟨Y.pull f,v,p.pull f a,fun _ _ _ _ _ b => g _ _ _ _ _ b⟩

omit [T2Space S] [T2Space Shat] in
theorem ReadyPlaces.later {M' : P.Pt → ℕ}
    (p : ReadyPlaces rot T M u₀ F) (a : Active u₀ w c i) (r : ∀ s, M s ≤ M' s) :
    ReadyPlaces rot T M' (snapshot w c i) F := by
  refine ⟨p.wb,?_⟩
  intro k Q f β π h I X D N w' c' i' Y rate time L z v e m b
  exact p.paid f π h X D v ⟨a.low.trans e.low,a.budget.trans e.budget⟩
    (fun s => (r _).trans (m s)) b

theorem quote (hd : χ.IsDisjoint) (t : 1 ≤ θ)
    (p : ReadyPlaces rot T M u₀ F) (g : Supply C M u₀)
    (v : ∀ t z L s x, (C.part t z L).on s x → Settled cap hd (T.part t z L) θ s x) :
    Check (kept C) rot.loose M u₀ (settledFee F θ) := by
  intro k Q f I X D N w c i time L z r a b e
  obtain ⟨Y,value,u,l⟩ := g
  have h := (p.pull f).later a b
  refine settled (cap := cap) hd t h.paid h.wb r
    ⟨a.transfer f b u,?_,e.pos,?_,e.clock⟩ ?_
  · exact fun _ _ j => l _ _ _ _ _ (e.on _ _ j).1
  · exact fun _ _ j => ⟨e.size _ _ j,(e.on _ _ j).2⟩
  exact fun _ _ j => v _ _ _ _ _ (e.on _ _ j).1

end PaintCost
#print axioms PaintCost.quote

end
end SCG.Hardy
