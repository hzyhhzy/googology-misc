import GM.Future
import Mathlib.Data.Finset.Max

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

theorem Live.from_rest {t : (future s).Pt} (h : Live (D.rest R s x) R t l)
    (d : D.on s x) : Live D R t.val (l ++ [x]) := by
  induction l with
  | nil =>
    exact (Live.nil _).cons (D.grow t.property d) (by simp [Fresh])
  | cons y l ih =>
    obtain ⟨u,n⟩ := h.all y (List.mem_cons_self ..)
    exact (ih h.tail).cons u (h.bad.2.append (by simpa [Fresh] using n))

def Gauge.rest (g : Gauge D R γ) (d : D.on s x) : Gauge (D.rest R s x) R γ where
  val t l := g.val t.val (l ++ [x])
  bound h := g.bound (h.from_rest d)
  ctrl h := g.ctrl (h.from_rest d)
  mono e h := g.mono e (h.from_rest d)
  step h := g.step (h.from_rest d)

/-- A fixed upper bound for an internal alphabet. The bound itself
must be a name at every state. -/
structure Meter (D : Family P A) (R : A → A → Prop) (a : O) where
  rank : Gauge D R Λ
  cap : ∀ s, rank.val s [] ≤ a
  ctrl : ∀ s, Hull Λ (P.names s) a

namespace Meter

def ofLight (y : Light D R) : Meter D R (κo j) :=
  ⟨y.choose,y.choose_spec,fun _ => Hull.cardinal (Ω_pos _) _⟩

def pull (y : Meter D R a) (f : Base P Q) : Meter (D.pull f) R a :=
  ⟨y.rank.pull f,fun s => y.cap (f.atP s),fun s => (y.ctrl _).mono le_rfl (f.names s)⟩

theorem first (d : D.on s x) : Live D R s [x] :=
  (Live.nil s).cons d (by simp [Fresh])

def next (y : Meter D R a) (d : D.on s x) :
    Meter (D.rest R s x) R (y.rank.val s [x]) :=
  ⟨y.rank.rest d,fun t => y.rank.mono t.property (first d),
    fun t => (y.rank.ctrl (first d)).mono le_rfl (P.grow t.property)⟩

theorem drop (y : Meter D R a) (d : D.on s x) : y.rank.val s [x] < a :=
  (y.rank.step (first d)).trans_le (y.cap _)

theorem drop_three (y : Meter D R a) (p : a ≤ Ω₃) (d : D.on s x) :
    y.rank.val s [x] < Ω₃ := (y.drop d).trans_le p

theorem finitely {I : Type} [Finite I] (y : Meter D R a) (p : 0 < a)
    (f : I → A) (e : ∀ i, D.on s (f i)) :
    ∃ b < a, Hull Λ (P.names s) b ∧ ∀ i, y.rank.val s [f i] ≤ b := by
  classical
  let _ := Fintype.ofFinite I
  let r i := y.rank.val s [f i]
  by_cases t : (Finset.univ : Finset I).Nonempty
  · obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ r t
    exact ⟨_,y.drop (e i),y.rank.ctrl (first (e i)),fun k => h _ (Finset.mem_univ k)⟩
  exact ⟨0,p,Hull.zero,fun i => (t ⟨i,Finset.mem_univ _⟩).elim⟩

#print axioms drop_three
#print axioms finitely

end Meter

end
end SCG.Upper
