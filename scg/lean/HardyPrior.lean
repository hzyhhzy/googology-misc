import HardyRooted
import HardyRepresent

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

open Upper.Parts
variable {T : Parts D R} {N : Q.Pt → ℕ}

namespace Record
theorem prior {h : Record T γ M f} {l : List B} {a : O} {d : ℕ}
    (p : Sized E S γ M g h.pt l a d) (u : a < κo (j+1)) :
    Sized (E.pull (project T γ M f)) S Λ amount g h l a d := by
  have hn : a ∈ Window.names γ j (P.names h.pt) h.time :=
    ⟨C.lower (p.name _ _ h.window.past (fun m => C.base (P.small m))) u,
      p.name.mono le_self_add (Set.Subset.refl _)⟩
  refine Sized.mk (Hull.name hn) p.size ?_
  intro t x e m z
  change Record T γ M f at t
  obtain ⟨b,v,w⟩ := p.step e.1 m z
  exact ⟨b,v,(prior (h := t) w (v.trans u)).more
    (Nat.add_le_add_right (max_le_max le_rfl t.frame_le) _)⟩
termination_by a
decreasing_by exact v

/-- A relative price becomes a rooted label at the next cardinal. The
    initial offset is paid only once the first label is actually used. -/
theorem earlier (T : Parts D R) (f : A → ℕ) (w : Priced E S γ M c g) :
    Rooted (E.pull (project T γ M f)) S amount (fun y => c + g y) := by
  intro h
  change Record T γ M f at h
  refine Sized.mk (Hull.cardinal (Ω_pos _) _) (Short.cardinal ((Nat.le_succ _).trans h.level)) ?_
  intro t y _e m _
  change Record T γ M f at t
  obtain ⟨a,u,p⟩ := w t.pt
  obtain ⟨b,v,w⟩ := p.step (P.refl _) m (by simp [Fresh])
  have z := v.trans u
  refine ⟨b,z,(prior (h := t) w z).relax ?_ le_rfl (fun _ => le_rfl)
    (fun _ => Nat.le_add_left ..)⟩
  change max (M t.pt+c) (M t.pt)+g y ≤ max h.budget t.budget + (c + g y)
  have i := t.frame_le
  omega

end Record

/-- Imports with costs. Uniform in the object type, alphabet and relation. -/
def Cargo (q : Base P Q) (M : P.Pt → ℕ) (N : Q.Pt → ℕ) (γ : O) : Prop :=
  ∀ {B : Type} {E : Family P B} {S : B → B → Prop} {c : ℕ} {g : B → ℕ},
    Priced E S γ M c g → Rooted (E.pull q) S N (fun y => c+g y)

theorem Cargo.use (p : Base P Q) (q : Cargo p M N γ) (w : Priced E S δ M c g)
    (r : δ ≤ γ) : Rooted (E.pull p) S N (fun y => c+g y) :=
  q (w.relax le_rfl r (fun _ => le_rfl) (fun _ => le_rfl))

#print axioms Record.earlier

end
end SCG.Hardy
