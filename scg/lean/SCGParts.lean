import SCGSmall

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- Properties of proper subobjects needed in the rank argument. -/
structure Parts (D : Family P A) (R : A → A → Prop) where
  size : A → ℕ
  part : A → A → Prop
  drop : ∀ {x y}, part y x → size y < size x
  on : ∀ {s x y}, D.on s x → part y x → D.on s y
  inherits : ∀ {x y z}, R z y → part y x → R z x

namespace Parts
variable {T : Parts D R} {v w : List (A × O)}

abbrev raw (v : List (A × O)) := v.map Prod.fst

def spent : List (A × O) → O
  | [] => 0
  | (_,b)::v => spent v + b

def seen (T : Parts D R) (v : List (A × O)) (y : A) : Prop :=
  ∃ x ∈ raw v, T.part y x

theorem seen_cons : T.seen ((x,b)::v) y ↔ T.part y x ∨ T.seen v y := by
  simp [seen,raw]

theorem seen_grow (h : T.seen v y) (w : List (A × O)) : T.seen (w++v) y := by
  obtain ⟨x,e,h⟩ := h
  exact ⟨x,by simpa only [raw,List.map_append] using List.mem_append_right (raw w) e,h⟩

def Allow (T : Parts D R) (v : List (A × O)) (y : A) :=
  T.seen v y ∨ Fresh R (raw v) y

theorem Allow.tail (h : T.Allow ((x,b)::v) y) (g : Bad R (raw ((x,b)::v))) :
    T.Allow v y := by
  rcases h with h|h
  · rcases seen_cons.mp h with e|e
    · exact Or.inr (fun z m r => g.2 z m (T.inherits r e))
    exact Or.inl e
  exact Or.inr fun _ m => h _ (List.mem_cons_of_mem _ m)

/-- The cap at a letter bounds every way of replacing it by a proper part. -/
def Caps (T : Parts D R) (γ : O) (s : P.Pt) (t : O) : List (A × O) → Prop
  | [] => True
  | (x,b)::v => Caps T γ s t v ∧ b ∈ Window.names γ j (P.names s) t ∧
      ∀ y, T.part y x → ∃ a < b, Small D R (fee γ j) s (y::raw v) a

namespace Caps

theorem tail (h : T.Caps γ s t ((x,b)::v)) : T.Caps γ s t v := h.1

theorem grow (h : T.Caps γ s t v) (e : P.ext s s') (k : t ≤ u) :
    T.Caps γ s' u v := by
  induction v with
  | nil => trivial
  | cons p v ih =>
    obtain ⟨x,b⟩ := p
    obtain ⟨g,⟨r,d⟩,h⟩ := h
    refine ⟨ih g,⟨r.trans_le (psi_mono _ k),d.mono le_rfl (P.grow e)⟩,?_⟩
    intro y a
    obtain ⟨z,bz,kz⟩ := h y a
    exact ⟨z,bz,kz.grow e⟩

theorem total (h : T.Caps γ s t v) : spent v ∈ Window.names γ j (P.names s) t := by
  induction v with
  | nil => exact ⟨psi_pos _ _, Hull.zero⟩
  | cons p v ih =>
    obtain ⟨x,b⟩ := p
    have a := ih h.1
    exact ⟨psi_principal _ _ a.1 h.2.1.1,a.2.add h.2.1.2⟩

end Caps
end Parts

end
end SCG.Upper
