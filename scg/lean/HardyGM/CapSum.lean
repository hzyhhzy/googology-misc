import HardyGM.Caps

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

open Hessenberg Upper.Binary

def addPrice (f : A → ℕ) (g : B → ℕ) : A ⊕ B → ℕ
  | .inl x => f x+1
  | .inr y => g y+1

theorem Sized.combine {w : List (A ⊕ B)} {s : P.Pt} {d : ℕ} {a b : O}
    (z : Sized D R γ M f s (leftHist w) a d)
    (u : Sized E S γ M g s (rightHist w) b d) :
    Sized (D.sum E) (either R S) γ M (addPrice f g) s w (plus a b) (d+1) := by
  refine Sized.mk (controlled z.name u.name) (z.size.natural u.size) ?_
  rintro t (x|y) v m l
  · obtain ⟨a',p,q⟩ := z.step (x := x) v m (fun _ i r => l _ (mem_left i) (.left r))
    refine ⟨plus a' b,plus_left _ p,?_⟩
    have h := combine (w := Sum.inl x :: w) q ((u.grow v).more (by omega))
    exact h.more (by rw [addPrice];omega)
  obtain ⟨b',p,q⟩ := u.step (x := y) v m (fun _ i r => l _ (mem_right i) (.right r))
  refine ⟨plus a b',plus_right _ p,?_⟩
  have h := combine (w := Sum.inr y :: w) ((z.grow v).more (by omega)) q
  exact h.more (by rw [addPrice];omega)
termination_by plus a b
decreasing_by
  · exact plus_left _ p
  · exact plus_right _ p

theorem Metered.sum (h : Metered D R M d f a) (v : Metered E S M e g b) :
    Metered (D.sum E) (either R S) M (max d e+1) (addPrice f g) (plus a b) := by
  refine ⟨plus_small _ h.small v.small,fun s => ?_⟩
  exact ((h.rate s).more (show M s+d ≤ M s + max d e by omega)).combine (w := [])
    ((v.rate s).more (by omega))

theorem Metered.finitely {I : Type} [Finite I] (h : Metered D R M d f a) (p : 0 < a)
    (r : I → A) (w : ∀ i, D.on s (r i)) (u : ∀ i, d+f (r i) ≤ n) :
    ∃ b < a, Shown (future s) (carryTo M s n) b 0 ∧
      ∀ i, Metered (D.rest R s (r i)) R (carryTo M s n) 0 f b := by
  let _ := Fintype.ofFinite I
  choose b l c using fun i => h.next (w i) (u i)
  by_cases t : (Finset.univ : Finset I).Nonempty
  · obtain ⟨i,_,z⟩ := Finset.exists_max_image Finset.univ b t
    exact ⟨b i,l i,(c i).shown,fun k => (c k).widen le_rfl (z _ (Finset.mem_univ k))
      (c i).small (c i).shown⟩
  exact ⟨0,p,⟨fun _ => Hull.zero,fun _ => Short.zero _⟩,fun i =>
    (t ⟨i,Finset.mem_univ _⟩).elim⟩

#print axioms Metered.sum
#print axioms Metered.finitely

end
end SCG.Hardy
