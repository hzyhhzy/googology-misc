import GM.Discharge

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- The cone of states accessible after making a particular choice. -/
def future (s : P.Pt) : Frame j where
  Pt := {t | P.ext s t}
  ext t u := P.ext t.val u.val
  refl t := P.refl t.val
  trans := fun a b => P.trans a b
  names t := P.names t.val
  grow e := P.grow e
  small v := P.small v

def forgetState (s : P.Pt) : Base P (future s) :=
  ⟨Subtype.val,le_rfl,fun e => e,fun _ => Set.Subset.refl _⟩

def Family.rest (D : Family P A) (R : A → A → Prop) (s : P.Pt) (x : A) :=
  (D.pull (forgetState s)).subset (fun y => ¬R x y)

theorem Small.restore {a : O} {l : List A} {t : (future s).Pt}
    (h : Small (D.rest R s x) R γ t l a) : Small D R γ t.val (l ++ [x]) a := by
  refine .mk h.ctrl ?_
  intro v y e d g
  let z : (future s).Pt := ⟨v,P.trans t.property e⟩
  obtain ⟨b,r,k⟩ := h.step (s' := z) e ⟨d,g x (by simp)⟩
    (fun i m => g i (List.mem_append_left _ m))
  exact ⟨b,r,k.restore⟩
termination_by a
decreasing_by exact r

theorem first_rank (b : Λ ≤ γ) (c : ∀ s, Hull Λ (P.names s) γ)
    (g : ∀ s x, D.on s x → Ranked (D.rest R s x) R γ) : Ranked D R (γ+1) := by
  have u : γ < γ+1 := Order.lt_succ _
  have v : Λ < γ+1 := b.trans_lt u
  apply ranked_iff.mpr
  intro s
  have k : C (γ+1) ↑j (γ+1) :=
    (c s _ _ v (fun m => C.base (P.small m))).add (C.one ((Ω_pos _).trans v))
  refine ⟨ψ j (γ+1),ψ_small _ _,Small.mk ?_ ?_⟩
  · exact ((c s).mono v.le (Set.Subset.refl _)).add (Hull.one ((Ω_pos _).trans v)) |>.psi le_rfl k
  intro t x _ d _
  obtain ⟨r⟩ := g t x d
  let w : (future t).Pt := ⟨t,P.refl _⟩
  have m := r.ctrl (Live.nil w)
  have l := C.lower (m ↑j _ u (fun h => C.base ((future t).small h))) (r.bound (Live.nil w))
  exact ⟨_,l,((r.raise u.le).small [] (Live.nil w)).restore⟩

#print axioms first_rank

end
end SCG.Upper
