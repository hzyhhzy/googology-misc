import SCGFillLink

namespace SCG.Incidence
noncomputable section
open scoped Classical
variable {X Y Z E F H I J : Type}
  {A : Incidence X E} {B : Incidence Y F} {C : Incidence Z H}
  {f : X → Y} {g : Y → Z} {i : I} {j : J}
  {x : X} {y : Y} {p p' : E} {q q' : F}
variable {d : Group A I} {e : Group B J} {φ : I → J}

structure Fitting (d : Group A I) (e : Group B J) (φ : I → J) where
  main : Model d.core e.core φ
  place : I → X → Y
  part : ∀ i, Model (d.cell i) (e.cell (φ i)) (place i)
  narrow : e.Narrow
  pass : e.Pass
  source : ∀ i p, d.core.pin i p → ∃ q ∈ main.net p, q ∈ (part i).net p
  target : ∀ i q, e.core.pin (φ i) q → ∃ p, q ∈ main.net p ∧ q ∈ (part i).net p

namespace Fitting

variable {r : Fitting d e φ} {i' : I}

def point (r : Fitting d e φ) (x : X) : Y := r.place (d.site x) x

theorem point_on (r : Fitting d e φ) (h : x ∈ A.node) :
    r.point x ∈ (e.cell (φ (d.site x))).node := (r.part _).point (d.located h)

theorem site (r : Fitting d e φ) (h : x ∈ A.node) : e.site (r.point x) = φ (d.site x) :=
  (r.point_on h).2

theorem inj (r : Fitting d e φ) : Set.InjOn r.point A.node := by
  intro x hx z hz eq
  have u : d.site x = d.site z :=
    r.main.inj trivial trivial ((r.site hx).symm.trans ((congrArg e.site eq).trans (r.site hz)))
  unfold point at eq
  rw [u] at eq
  exact (r.part _).inj ⟨hx,u⟩ (d.located hz) eq

theorem vacant (r : Fitting d e φ) : Model.unused e d.core φ ⊆ A.free B r.point := by
  rintro _ ⟨u,v,w⟩
  refine ⟨u,?_⟩
  rintro ⟨x,b,rfl⟩
  exact w ⟨_,trivial,(r.site b).symm⟩

theorem vacant_cell (r : Fitting d e φ) (i : I) :
    (d.cell i).free (e.cell (φ i)) (r.place i) ⊆ A.free B r.point := by
  rintro _ ⟨⟨h,l⟩,w⟩
  refine ⟨h,?_⟩
  rintro ⟨x,b,rfl⟩
  have u : d.site x = i := r.main.inj trivial trivial ((r.site b).symm.trans l)
  exact w ⟨x,⟨b,u⟩,by rw [point,u]⟩

def combined (r : Fitting d e φ) (p : E) :=
  {q | q ∈ r.main.fill p ∨ ∃ i, q ∈ (r.part i).net p}

theorem from_part (h : q ∈ (r.part i).net p) (k : q ∈ e.outer) : q ∈ r.main.net p := by
  obtain ⟨z,u,w⟩ := r.target i q ⟨k,((r.part i).lives h).2⟩
  exact ((r.part i).apart w h) ▸ u

theorem from_outer (h : q ∈ r.combined p) (k : q ∈ e.outer) : q ∈ r.main.net p := by
  rcases h with h|⟨_,h⟩
  · exact Model.filled h k
  exact from_part h k

theorem inside (h : q ∈ r.main.fill p) (k : q ∈ (r.part i).net p') : p = p' := by
  by_cases o : q ∈ e.outer
  · exact r.main.apart (Model.filled h o) (from_part k o)
  obtain ⟨j,u,m,_⟩ := (show _ ∨ _ from h).resolve_left (fun z => o (r.main.lives z).2)
  have ne : j ≠ φ i := fun e => u.1.2 ⟨i,trivial,e.symm⟩
  exact (o (Group.overlap m ((r.part i).lives k).2 ne)).elim

theorem apart (h : q ∈ r.combined p) (k : q ∈ r.combined p') : p = p' := by
  rcases h with h|⟨i,h⟩ <;> rcases k with k|⟨j,k⟩
  · exact Model.fill_apart r.narrow h k
  · exact inside h k
  · exact (inside k h).symm
  by_cases u : φ i = φ j
  · obtain rfl : i = j := r.main.inj trivial trivial u
    exact (r.part _).apart h k
  have b := Group.overlap ((r.part i).lives h).2 ((r.part j).lives k).2 u
  exact r.main.apart (from_part h b) (from_part k b)

end Fitting

end
end SCG.Incidence
