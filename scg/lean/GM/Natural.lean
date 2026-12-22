import GM.Insert

namespace SCG.Buchholz
noncomputable section
open scoped Classical
namespace Hessenberg
variable {a b p q u v α β θ γ : O} {L M N : List O} {i : Idx} {X : Set O}

theorem decompose (h : C θ i a) : ∀ x ∈ terms a, C θ i x := by
  refine C.recCases (P := fun a => ∀ x ∈ terms a, C θ i x) h ?_ ?_ ?_
  · intro y k x m
    exact C.base (((member m).trans_eq (restores y)).trans_lt k)
  · intro y z _ _ u v x m
    obtain ⟨L,d,e,t⟩ := join (normal y) (normal z)
    rw [restores,restores] at e
    rw [unique (normal _) d ((restores _).trans e.symm)] at m
    exact (t _ m).elim (u _) (v _)
  intro j y g a p _ x m
  rw [unique (normal _) (NF.one (psi_pos j y) (psi_principal j y))
    ((restores _).trans (add_zero _).symm)] at m
  obtain rfl := List.mem_singleton.mp m
  exact C.collapse g a p

theorem in_c (h : ∀ x ∈ L, C θ i x) : C θ i (val L) := by
  induction L with
  | nil => exact .base (Ω_pos _)
  | cons y L ih =>
    exact (h _ (List.mem_cons_self ..)).add (ih fun _ e => h _ (List.mem_cons_of_mem _ e))

/-- Natural sum without an increase of the cardinal level. -/
def plus (a b : O) := val (combine (terms a) (terms b))

theorem plus_comm (a b : O) : plus a b = plus b a := by
  unfold plus
  rw [combine_comm (normal a) (normal b)]

@[simp] theorem zero_plus (a : O) : plus 0 a = a := by
  unfold plus
  rw [unique (normal _) .nil (restores 0)]
  exact restores a

@[simp] theorem plus_zero (a : O) : plus a 0 = a := by rw [plus_comm,zero_plus]

theorem plus_right (a : O) : StrictMono (plus a) := by
  intro b c e
  exact combine_lt (normal a) (normal b) (normal c) (by simpa)

theorem plus_left (a : O) : StrictMono (fun x => plus x a) := by
  intro b c e
  change plus b a < plus c a
  rw [plus_comm b a,plus_comm c a]
  exact plus_right a e

theorem plus_mono (h : a ≤ u) (g : b ≤ v) : plus a b ≤ plus u v :=
  ((plus_left b).monotone h).trans ((plus_right u).monotone g)

theorem plus_lt (d : 0 < p) (h : Principal p) (l : a < p) (r : b < p) : plus a b < p := by
  apply below d h
  intro x m
  rcases List.mem_append.mp ((combine_perm _ _).mem_iff.mp m) with n|n
  · exact ((member n).trans_eq (restores _)).trans_lt l
  exact ((member n).trans_eq (restores _)).trans_lt r

theorem plus_small (i : Idx) (l : a < Ω i) (r : b < Ω i) : plus a b < Ω i :=
  plus_lt (Ω_pos _) (Ω_principal _) l r

theorem controlled (l : Hull γ X a) (r : Hull γ X b) : Hull γ X (plus a b) := by
  intro i θ e m
  apply in_c
  intro x d
  rcases List.mem_append.mp ((combine_perm _ _).mem_iff.mp d) with n|n
  · exact decompose (l _ _ e m) _ n
  exact decompose (r _ _ e m) _ n

#print axioms controlled
#print axioms plus_right
#print axioms plus_small

end Hessenberg
end
end SCG.Buchholz
