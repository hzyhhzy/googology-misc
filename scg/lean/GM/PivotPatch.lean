import GM.Pivot
import GM.Reorder

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

open ColourScheme

def move (M : Pivot χ.Ω3) (hd : χ.IsDisjoint) (p : Spin) (a : Colour hd) : Colour hd :=
  if h : a.1 ∈ χ.Ω3.E then ⟨M.act p a.1,Or.inl (Or.inr (M.valid p a.1 h))⟩ else a

theorem moving (M : Pivot χ.Ω3) (p : Spin) {a : Colour hd} (h : a.1 ∈ χ.Ω3.E) :
    (M.move hd p a).1 = M.act p a.1 := by simp [move,h]

theorem idle (M : Pivot χ.Ω3) (p : Spin) {a : Colour hd} (h : a.1 ∉ χ.Ω3.E) :
    M.move hd p a = a := dite_eq_right h

def patch (M : Pivot χ.Ω3) (hd : χ.IsDisjoint) : Motion (Colour hd) where
  active a := a.1 ∈ χ.Ω3.E ∧ M.active a.1
  act := M.move hd
  one := by
    intro a
    by_cases h : a.1 ∈ χ.Ω3.E
    · exact Subtype.ext ((M.moving 1 h).trans (M.one _))
    exact M.idle 1 h
  comp := by
    intro p q a
    by_cases h : a.1 ∈ χ.Ω3.E
    · have m : (M.move hd q a).1 ∈ χ.Ω3.E := by rw [M.moving _ h]; exact M.valid _ _ h
      apply Subtype.ext
      rw [M.moving _ m,M.moving _ h,M.moving _ h,M.comp]
    rw [M.idle _ h,M.idle _ h,M.idle _ h]
  stays := by
    intro p a
    by_cases h : a.1 ∈ χ.Ω3.E
    · rw [M.moving _ h,M.stays]
      simp [M.valid p _ h,h]
    rw [M.idle _ h]
  still := by
    intro p a u
    by_cases h : a.1 ∈ χ.Ω3.E
    · exact Subtype.ext ((M.moving p h).trans (M.still p _ fun b => u ⟨h,b⟩))
    exact M.idle _ h

theorem cold (M : Pivot χ.Ω3) {a : Colour hd} (h : a.1 ∉ χ.Ω3.E) :
    ¬(M.patch hd).active a := fun t => h t.1

theorem compatible (M : Pivot χ.Ω3) (hd : χ.IsDisjoint) :
    (M.patch hd).Compatible (· ≤ ·) := by
  intro a b h
  by_cases t : a.1 ∉ χ.Ω3.E ∧ b.1 ∉ χ.Ω3.E
  · refine ⟨iff_of_false (M.cold t.1) (M.cold t.2),fun p => ?_⟩
    rwa [(M.patch hd).still _ _ (M.cold t.1),(M.patch hd).still _ _ (M.cold t.2)]
  change χ.unionLE a.1 b.1 at h
  rcases h with ⟨u,v,_⟩|⟨u,v,g⟩|⟨s,m,u,v,_⟩
  · exact (t ⟨disjoint_left.mp hd.disj_2_3 u,disjoint_left.mp hd.disj_2_3 v⟩).elim
  · refine ⟨and_congr (iff_of_true u v) (M.compat _ _ g).1,fun p => ?_⟩
    change χ.unionLE (M.move hd p a).1 (M.move hd p b).1
    rw [M.moving _ u,M.moving _ v]
    exact Or.inr (Or.inl ⟨M.valid _ _ u,M.valid _ _ v,(M.compat _ _ g).2 p⟩)
  have d := disjoint_right.mp (hd.disj_3_S _ m)
  exact (t ⟨d u,d v⟩).elim

theorem key (hd : χ.IsDisjoint) (h : e ∈ x.Γ.E) :
    (x.colour hd e).1 ∈ χ.Ω3.E ↔ (tilde e).ncard = 3 := by
  rw [x.colour_val hd h]
  rcases x.cases h with ⟨_,a,b⟩|⟨_,a,b⟩|⟨c,s,m,_,b⟩
  · exact iff_of_false (disjoint_left.mp hd.disj_2_3 b) (by omega)
  · exact iff_of_true b a
  have g := (x.Γ.border_edge _ h c).1
  exact iff_of_false (disjoint_right.mp (hd.disj_3_S _ m) b) (by omega)

theorem line (M : Pivot χ.Ω3) (hd : χ.IsDisjoint) (t : Set S → Spin)
    (x : ColouredPainting χ) :
    ((M.patch hd).roll t (x.toPatchwork hd)).Agrees ((M.rep t x).toPatchwork hd) := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,?_⟩
  · intro e h
    change (M.patch hd).word (t e) (x.colour hd e) (x.Γ.γ e) = (M.rep t x).Γ.γ e
    rw [γ]
    unfold Motion.word
    have g : (M.patch hd).active (x.colour hd e) ↔ (tilde e).ncard = 3 ∧ M.active (x.φ e) :=
      and_congr (key hd h) (by rw [x.colour_val hd h])
    simp only [g]
    by_cases z : (tilde e).ncard = 3 <;> simp [z,step]
  intro e h
  apply Subtype.ext
  change (M.move hd (t e) (x.colour hd e)).1 = ((M.rep t x).colour hd e).1
  rw [(M.rep t x).colour_val hd h,φ]
  by_cases a : (x.colour hd e).1 ∈ χ.Ω3.E
  · rw [M.moving _ a,x.colour_val hd h,use _ ((key hd h).mp a)]
  rw [M.idle _ a,x.colour_val hd h,step,ite_eq_right (mt (key hd h).mpr a),M.one]

theorem recover (h : (M.patch hd).flex (x.toPatchwork hd) (y.toPatchwork hd)) :
    M.loose x y := by
  obtain ⟨t,v,e,r⟩ := h
  exact ⟨t,inflation_of_simulated hd
    ⟨v,e,r.congr (M.line hd t x) (Patchwork.Agrees.rfl _)⟩⟩

#print axioms recover

end Pivot

end Paint

end
end SCG.GMT
