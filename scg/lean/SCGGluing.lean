import SCGFitting

namespace SCG.Incidence
noncomputable section
open scoped Classical
variable {X Y Z E F H I J : Type}
  {A : Incidence X E} {B : Incidence Y F} {C : Incidence Z H}
  {f : X → Y} {g : Y → Z} {i : I} {j : J}
  {x : X} {y : Y} {p p' : E} {q q' : F}
variable {d : Group A I} {e : Group B J} {φ : I → J}

namespace Fitting
variable (r : Fitting d e φ)

theorem joined (h : p ∈ A.wire) :
    Joined (B.through (A.free B r.point)) (r.combined p) := by
  obtain ⟨i,ip⟩ := d.belongs h
  obtain ⟨q,g⟩ := ((r.part i).joined ip).some
  refine ⟨⟨q,Or.inr ⟨i,g⟩⟩,?_⟩
  intro P step
  have cell (j : I) (s : p ∈ (d.cell j).wire) :
      ∀ a ∈ (r.part j).net p, P a → ∀ b ∈ (r.part j).net p, P b := by
    apply ((r.part j).joined s).go P
    rintro a k b l ⟨y,m,u,v⟩
    exact step _ (Or.inr ⟨j,k⟩) _ (Or.inr ⟨j,l⟩) ⟨y,r.vacant_cell j m,u,v⟩
  by_cases e : p ∈ d.outer
  · have core : ∀ a ∈ r.main.fill p, P a → ∀ b ∈ r.main.fill p, P b := by
      apply (Model.fill_link r.pass r.main e).go P
      rintro a k b l ⟨y,m,u,v⟩
      exact step _ (Or.inl k) _ (Or.inl l) ⟨y,r.vacant m,u,v⟩
    intro x hx b y hy
    have yes : ∀ z ∈ r.main.fill p, P z := by
      rcases hx with u|⟨j,u⟩
      · exact core x u b
      have w := ((r.part _).lives u).1
      obtain ⟨z,m,v⟩ := r.source j p ⟨e,w⟩
      exact core z (Or.inl m) (cell _ w _ u b _ v)
    rcases hy with t|⟨j,t⟩
    · exact yes _ t
    have w := ((r.part _).lives t).1
    obtain ⟨z,m,v⟩ := r.source j p ⟨e,w⟩
    exact cell _ w z v (yes _ (Or.inl m)) _ t
  have inside (x) (u : x ∈ r.combined p) : x ∈ (r.part i).net p := by
    rcases u with u|⟨j,u⟩
    · exact (e (Model.fill_lives u).1).elim
    obtain rfl : i = j := by_contra fun ne => e (Group.overlap ip ((r.part _).lives u).1 ne)
    exact u
  exact fun x u v y w => cell _ ip _ (inside _ u) v _ (inside _ w)

def glue : Model A B r.point where
  point h := (r.point_on h).1
  inj := r.inj
  net := r.combined
  lives := by
    rintro p q (h|⟨i,h⟩)
    · exact ⟨d.inside (Model.fill_lives h).1,(Model.fill_lives h).2⟩
    have w := (r.part i).lives h
    exact ⟨Group.orig w.1,Group.orig w.2⟩
  apart := apart
  joined := r.joined
  atPin := by
    intro x p hx h
    obtain ⟨q,q',k⟩ := (r.part _).atPin (d.located hx) h
    exact ⟨q,Or.inr ⟨_,q'⟩,k⟩

theorem carries (h : q ∈ r.main.net p) : q ∈ r.glue.net p := Or.inl (Or.inl h)

#print axioms glue

end Fitting

end
end SCG.Incidence
