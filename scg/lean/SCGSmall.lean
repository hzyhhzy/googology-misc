import SCGFrame

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- Controlled rank at a state. The next move may use any extension. -/
def Small (D : Family P A) (R : A → A → Prop) (γ : O) (s : P.Pt) (l : List A) (a : O) : Prop :=
  Hull γ (P.names s) a ∧ ∀ {s' x}, P.ext s s' → D.on s' x → Fresh R l x →
    ∃ b, ∃ _h : b < a, Small D R γ s' (x::l) b
termination_by a

namespace Small

theorem mk (name : Hull γ (P.names s) a)
    (lower : ∀ {s' x}, P.ext s s' → D.on s' x → Fresh R l x →
      ∃ b < a, Small D R γ s' (x::l) b) : Small D R γ s l a := by
  rw [Small]
  refine ⟨name,?_⟩
  intro s' x e d f
  obtain ⟨b,h,r⟩ := lower e d f
  exact ⟨b,h,r⟩

theorem ctrl (h : Small D R γ s l a) : Hull γ (P.names s) a := by rw [Small] at h; exact h.1

theorem step (h : Small D R γ s l a) (e : P.ext s s') (d : D.on s' x) (f : Fresh R l x) :
    ∃ b < a, Small D R γ s' (x::l) b := by
  rw [Small] at h
  obtain ⟨b,v,w⟩ := h.2 e d f
  exact ⟨b,v,w⟩

theorem grow (h : Small D R γ s l a) (e : P.ext s s') : Small D R γ s' l a :=
  .mk (h.ctrl.mono le_rfl (P.grow e)) fun g => h.step (P.trans e g)

def cost (D : Family P A) (R : A → A → Prop) (γ : O) (s : P.Pt) (l : List A) : O :=
  sInf {a | Small D R γ s l a}

theorem min (h : Small D R γ s l a) : Small D R γ s l (cost D R γ s l) :=
  csInf_mem (s := {a | Small D R γ s l a}) ⟨_,h⟩

theorem le (h : Small D R γ s l a) : cost D R γ s l ≤ a :=
  csInf_le' (s := {a | Small D R γ s l a}) h

def Roots (D : Family P A) (R : A → A → Prop) (γ : O) :=
  ∀ s, ∃ a < κo (j+1), Small D R γ s [] a

theorem at_live (r : Roots D R γ) (h : Live D R s l) :
    ∃ a < κo (j+1), Small D R γ s l a := by
  induction l with
  | nil => exact r _
  | cons x l ih =>
    obtain ⟨_,b,t⟩ := ih h.tail
    obtain ⟨a,d,a'⟩ := t.step (P.refl _) (h.all x (by simp)) h.bad.2
    exact ⟨a,d.trans b,a'⟩

def gauge (r : Roots D R γ) : Gauge D R γ where
  val := cost D R γ
  bound h := by obtain ⟨_,b,t⟩ := at_live r h; exact t.le.trans_lt b
  ctrl h := by obtain ⟨_,_,t⟩ := at_live r h; exact t.min.ctrl
  mono e h := by obtain ⟨_,_,t⟩ := at_live r h; exact (t.min.grow e).le
  step := by
    intro s x l h
    obtain ⟨_,_,t⟩ := at_live r h.tail
    obtain ⟨_,b,f⟩ := t.min.step (P.refl _) (h.all x (by simp)) h.bad.2
    exact f.le.trans_lt b

end Small

theorem Gauge.small (g : Gauge D R γ) {s : P.Pt} (l : List A) (h : Live D R s l) :
    Small D R γ s l (g.val s l) := by
  refine .mk (g.ctrl h) ?_
  intro s' x e d f
  exact ⟨_,g.down e h d f,g.small _ ((h.grow e).cons d f)⟩
termination_by g.val s l
decreasing_by exact g.down e h d f

theorem ranked_iff : Ranked D R γ ↔ Small.Roots D R γ := by
  constructor
  · rintro ⟨g⟩ s
    exact ⟨_,g.bound (Live.nil s),g.small [] (Live.nil _)⟩
  · exact fun h => ⟨Small.gauge h⟩

#print axioms ranked_iff

end
end SCG.Upper
