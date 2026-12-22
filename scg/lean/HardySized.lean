import HardyShort

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}

/-- A rank witness carries an absolute logarithmic budget d. A move may
reuse the larger of d and the new frame budget, plus the new object's cost.
The witness need not be a minimum over all ordinal assignments. -/
def Sized (D : Family P A) (R : A → A → Prop) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ)
    (s : P.Pt) (l : List A) (a : O) (d : ℕ) : Prop :=
  Hull γ (P.names s) a ∧ Short d a ∧ ∀ {s' x}, P.ext s s' → D.on s' x → Fresh R l x →
    ∃ b, ∃ _h : b < a, Sized D R γ M f s' (x::l) b (max d (M s') + f x)
termination_by a

def Priced (D : Family P A) (R : A → A → Prop) (γ : O) (M : P.Pt → ℕ)
    (c : ℕ) (f : A → ℕ) :=
  ∀ s, ∃ a < κo (j+1), Sized D R γ M f s [] a (M s+c)

namespace Sized

theorem mk (name : Hull γ (P.names s) a) (size : Short d a)
    (lower : ∀ {s' x}, P.ext s s' → D.on s' x → Fresh R l x →
      ∃ b < a, Sized D R γ M f s' (x::l) b (max d (M s') + f x)) :
    Sized D R γ M f s l a d := by
  rw [Sized]
  refine ⟨name,size,?_⟩
  intro s' x e j r
  obtain ⟨b,v,h⟩ := lower e j r
  exact ⟨b,v,h⟩

theorem name (h : Sized D R γ M f s l a d) : Hull γ (P.names s) a := by rw [Sized] at h;exact h.1

theorem size (h : Sized D R γ M f s l a d) : Short d a := by rw [Sized] at h;exact h.2.1

theorem step (h : Sized D R γ M f s l a d) (v : P.ext s s') (u : D.on s' x) (r : Fresh R l x) :
    ∃ b < a, Sized D R γ M f s' (x::l) b (max d (M s') + f x) := by
  rw [Sized] at h
  obtain ⟨b,e,p⟩ := h.2.2 v u r
  exact ⟨b,e,p⟩

theorem plain {s : P.Pt} {l : List A} {a : O} {d : ℕ} (h : Sized D R γ M f s l a d) : Small D R γ s l a := by
  refine Upper.Small.mk h.name ?_
  intro s' x e j r
  obtain ⟨b,v,u⟩ := h.step e j r
  exact ⟨b,v,plain u⟩
termination_by a
decreasing_by exact v

theorem grow (h : Sized D R γ M f s l a d) (v : P.ext s s') :
    Sized D R γ M f s' l a d :=
  mk (h.name.mono le_rfl (P.grow v)) h.size fun g => h.step (P.trans v g)

theorem relax {s : P.Pt} {l : List A} {a : O} {d e : ℕ} {N : P.Pt → ℕ} {g : A → ℕ}
    (h : Sized D R γ M f s l a d) (v : d ≤ e) (r : γ ≤ δ)
    (p : ∀ t, M t ≤ N t) (w : ∀ x, f x ≤ g x) : Sized D R δ N g s l a e := by
  refine mk (h.name.mono r (Set.Subset.refl _)) (h.size.more v) ?_
  intro s' x k i u
  obtain ⟨b,t,q⟩ := h.step k i u
  exact ⟨b,t,relax q (Nat.add_le_add (max_le_max v (p _)) (w _)) r p w⟩
termination_by a
decreasing_by exact t

theorem more (h : Sized D R γ M f s l a d) (v : d ≤ e) : Sized D R γ M f s l a e :=
  h.relax v le_rfl (fun _ => le_rfl) (fun _ => le_rfl)

end Sized

theorem Priced.plain (h : Priced D R γ M k f) : Ranked D R γ := by
  apply ranked_iff.mpr
  intro s
  obtain ⟨a,u,v⟩ := h s
  exact ⟨a,u,v.plain⟩

theorem Priced.relax {N : P.Pt → ℕ} {g : A → ℕ} (h : Priced D R γ M d f)
    (v : d ≤ e) (r : γ ≤ δ) (p : ∀ t, M t ≤ N t) (w : ∀ x, f x ≤ g x) :
    Priced D R δ N e g := by
  intro s
  obtain ⟨a,u,t⟩ := h s
  exact ⟨a,u,t.relax (Nat.add_le_add (p _) v) r p w⟩

#print axioms Priced.plain
#print axioms Priced.relax

end
end SCG.Hardy
