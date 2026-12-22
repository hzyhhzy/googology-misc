import HardyGM.Books
import GM.PivotMoved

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

def moved (T : Roster P (Place χ)) : Roster P (Place χ) where
  all := Paint.moves T.all
  part t z L := Paint.moves (T.part t z L)
  forget := by
    rintro _ _ _ _ _ ⟨i,p,k⟩
    exact ⟨i,T.forget p,k⟩
  more := by
    rintro _ _ _ _ _ l r _ _ ⟨i,p,k⟩
    exact ⟨i,T.more l r p,k⟩

theorem ReadyPlaces.moves [T2Space S] (a : ReadyPlaces rot T M u₀ F) :
    ReadyPlaces rot (moved T) M u₀ F := by
  refine ⟨IsWellBehavedPlaces.mono (theorem_9_4_proof a.wb) ?_,?_⟩
  · rintro x ⟨s,i,p,g⟩
    exact ⟨i,⟨s,p⟩,g⟩
  intro k Q f β π h I X D N w c i Y rate time L z v act m b
  let J := {y : I × Place χ × (S ≃ₜ S) // IsPlaceHomeoImage y.2.1 (X y.1).place y.2.2}
  let k := fun y : J => y.val.1
  let E := fun y : J => Paint.moved (X (k y)) y.val.2.1 y.val.2.2 y.property
  let A : Family Q J := {
    on s y := D.on s (k y) ∧ (T.part (time (k y)) (z (k y)) (L (k y))).on (f.atP s) y.val.2.1
    grow h u := ⟨D.grow h u.1,(T.part _ _ _).grow (f.mono h) u.2⟩ }
  have B : LabelBudget w c E A N i (T.pull f) π Y rate (F.initial w.top)
      (time ∘ k) (L ∘ k) (z ∘ k) := by
    refine ⟨b.paid,b.valid,fun _ _ e => e.2,?_,fun _ => b.pos _,fun _ _ e => b.size _ _ e.1,?_,
      b.clock.pre k⟩
    · exact fun s y e a u => b.used _ _ e.1 (y.property.2.2.2.2.choose a)
        (y.property.2.2.2.2.choose_spec.1.mapsTo u)
    intro s y e
    exact le_trans (y.property.2.2.2.2.choose_spec.1.ncard_eq.le) (b.arms _ _ e.1)
  have p := a.paid f π h E A v act m B
  refine p.represent (fun x y => k y = x) ?_ ?_
  · intro s x d
    obtain ⟨B,u,g,e⟩ := b.place _ _ d
    exact ⟨⟨(x,B,g),e⟩,⟨d,u⟩,rfl,le_rfl⟩
  rintro _ _ x y rfl rfl u
  exact Or.imp (Pivot.moved_back x.property y.property) id u

theorem ReadyPlaces.pull (a : ReadyPlaces rot T M u₀ F) (f : Base P Q) :
    ReadyPlaces rot (T.pull f) (M ∘ f.atP) u₀ F :=
  ⟨IsWellBehavedPlaces.mono a.wb (by rintro _ ⟨s,h⟩;exact ⟨_,h⟩),Places.pull a.paid f⟩

theorem ReadyPlaces.sub {T' : Roster P (Place χ)} (a : ReadyPlaces rot T M u₀ F)
    (all : ∀ s x, T'.all.on s x → T.all.on s x)
    (part : ∀ t z L s x, (T'.part t z L).on s x → (T.part t z L).on s x) :
    ReadyPlaces rot T' M u₀ F :=
  ⟨IsWellBehavedPlaces.mono a.wb (by rintro _ ⟨s,h⟩;exact ⟨s,all _ _ h⟩),Places.sub a.paid part⟩

end PaintCost
#print axioms PaintCost.ReadyPlaces.moves
end
end SCG.Hardy
