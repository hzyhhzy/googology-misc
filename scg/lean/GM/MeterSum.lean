import GM.FirstDrop
import GM.Natural

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

theorem Live.forward (h : Live D R s l) (f : A → B)
    (e : ∀ x, D.on s x → E.on s (f x))
    (k : ∀ x y, D.on s x → D.on s y → S (f x) (f y) → R x y) :
    Live E S s (l.map f) := by
  induction l with
  | nil => exact .nil s
  | cons x l ih =>
    have u := h.all _ (List.mem_cons_self ..)
    exact (ih h.tail).cons (e _ u)
      (h.bad.2.reflect fun _ m => k _ _ (h.tail.all _ m) u)

def Gauge.map (g : Gauge E S γ) (f : A → B)
    (e : ∀ s x, D.on s x → E.on s (f x))
    (k : ∀ s x y, D.on s x → D.on s y → S (f x) (f y) → R x y) :
    Gauge D R γ where
  val s l := g.val s (l.map f)
  bound h := g.bound (h.forward f (e _) (k _))
  ctrl h := g.ctrl (h.forward f (e _) (k _))
  mono u h := g.mono u (h.forward f (e _) (k _))
  step h := g.step (h.forward f (e _) (k _))

def Meter.map (g : Meter E S a) (f : A → B)
    (e : ∀ s x, D.on s x → E.on s (f x))
    (k : ∀ s x y, D.on s x → D.on s y → S (f x) (f y) → R x y) :
    Meter D R a :=
  ⟨g.rank.map f e k,g.cap,g.ctrl⟩

def Meter.grow (g : Meter D R a) (h : a ≤ b) (c : ∀ s, Hull Λ (P.names s) b) :
    Meter D R b :=
  ⟨g.rank,fun s => (g.cap s).trans h,c⟩

theorem Meter.paid {b0 : Charge} (g : Meter D R a) (v : Visible b0 P) : Paid b0 D R :=
  Paid.of_ranked v ⟨g.rank⟩ (limit_large b0 0)

namespace Binary
variable {w : List (A ⊕ B)}

def leftHist : List (A ⊕ B) → List A
  | [] => []
  | (.inl x)::l => x::leftHist l
  | (.inr _)::l => leftHist l

def rightHist : List (A ⊕ B) → List B
  | [] => []
  | (.inl _)::l => rightHist l
  | (.inr x)::l => x::rightHist l

theorem mem_left (m : x ∈ leftHist w) : Sum.inl x ∈ w := by
  induction w with
  | nil => cases m
  | cons a w ih =>
    cases a with
    | inl a =>
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (ih m)
    | inr => exact List.mem_cons_of_mem _ (ih m)

theorem mem_right {y : B} (m : y ∈ rightHist w) : Sum.inr y ∈ w := by
  induction w with
  | nil => cases m
  | cons a w ih =>
    cases a with
    | inl => exact List.mem_cons_of_mem _ (ih m)
    | inr =>
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (ih m)

theorem halves (h : Live (D.sum E) (either R S) s w) :
    Live D R s (leftHist w) ∧ Live E S s (rightHist w) := by
  induction w with
  | nil => exact ⟨.nil _,.nil _⟩
  | cons a w ih =>
    obtain ⟨u,v⟩ := ih h.tail
    have b := h.all _ (List.mem_cons_self ..)
    cases a with
    | inl =>
      exact ⟨u.cons b (fun y m p => h.bad.2 _ (mem_left m) (.left p)),v⟩
    | inr =>
      exact ⟨u,v.cons b (fun y m p => h.bad.2 _ (mem_right m) (.right p))⟩

open Hessenberg

def addGauge (d : Gauge D R γ) (e : Gauge E S γ) : Gauge (D.sum E) (either R S) γ where
  val s w := plus (d.val s (leftHist w)) (e.val s (rightHist w))
  bound h := plus_small _ (d.bound (halves h).1) (e.bound (halves h).2)
  ctrl h := controlled (d.ctrl (halves h).1) (e.ctrl (halves h).2)
  mono u h := plus_mono (d.mono u (halves h).1) (e.mono u (halves h).2)
  step := by
    rintro s (x|y) w h
    · exact plus_left _ (d.step (halves h).1)
    exact plus_right _ (e.step (halves h).2)
end Binary

def Meter.sum (g : Meter D R a) (h : Meter E S b) :
    Meter (D.sum E) (either R S) (Hessenberg.plus a b) :=
  ⟨Binary.addGauge g.rank h.rank,fun s => Hessenberg.plus_mono (g.cap s) (h.cap s),
    fun s => Hessenberg.controlled (g.ctrl s) (h.ctrl s)⟩

#print axioms Meter.sum
#print axioms Meter.map

end
end SCG.Upper
