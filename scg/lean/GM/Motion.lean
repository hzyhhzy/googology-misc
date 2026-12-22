import GM.Spin

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open GraphMinor.GM18
variable {α β Ω Φ : Type}
/-- Active entries label real ternary edges. At all other entries the
permutation is ignored, including in the ordering of the ends. -/
structure Motion (α : Type) where
  active : α → Prop
  act : Spin → α → α
  one : ∀ x, act 1 x = x
  comp : ∀ p q x, act p (act q x) = act (p.trans q) x
  stays : ∀ p x, active (act p x) ↔ active x
  still : ∀ p x, ¬active x → act p x = x

namespace Motion
variable {A : Motion Ω} {B : Motion Φ}

def Compatible (A : Motion Ω) (R : Ω → Ω → Prop) :=
  ∀ x y, R x y → (A.active x ↔ A.active y) ∧ ∀ p, R (A.act p x) (A.act p y)

def Extends (A : Motion Ω) (B : Motion Φ) (i : Ω → Φ) :=
  ∀ x, (B.active (i x) ↔ A.active x) ∧ ∀ p, B.act p (i x) = i (A.act p x)

theorem Extends.id (A : Motion Ω) : A.Extends A _root_.id :=
  fun _ => ⟨Iff.rfl,fun _ => rfl⟩

theorem Extends.trans {δ} {C : Motion δ} {i : Ω → Φ} {u : Φ → δ}
    (h : A.Extends B i) (g : B.Extends C u) : A.Extends C (u ∘ i) := by
  intro x
  refine ⟨(g _).1.trans (h _).1,fun p => ?_⟩
  rw [Function.comp_apply,(g _).2,(h _).2]
  rfl

def trivial (α : Type) : Motion α :=
  ⟨fun _ => False,fun _ x => x,fun _ => rfl,fun _ _ _ => rfl,
    fun _ _ => Iff.rfl,fun _ _ _ => rfl⟩

def left (A : Motion Ω) (Φ : Type) : Motion (Ω ⊕ Φ) where
  active := Sum.elim A.active (fun _ => False)
  act p := Sum.map (A.act p) id
  one := by rintro (_|_) <;> simp [A.one]
  comp := by rintro p q (_|_) <;> simp [A.comp]
  stays := by
    rintro p (x|x)
    · exact A.stays _ _
    rfl
  still := by
    rintro p (x|x) h
    · exact congrArg Sum.inl (A.still _ x h)
    rfl

def plus (A : Motion Ω) (Φ : Type) : Motion (DisjointUnionQuasiOrder Ω Φ) := A.left Φ

theorem incl [Preorder Ω] (A : Motion Ω) (Φ : Type) [Preorder Φ] :
    A.Extends (A.plus Φ) (DisjointUnionQuasiOrder.inlEmb Ω Φ) :=
  fun _ => ⟨Iff.rfl,fun _ => rfl⟩

theorem Compatible.plus [Preorder Ω] (h : A.Compatible (· ≤ ·)) (Φ : Type) [Preorder Φ] :
    (A.plus Φ).Compatible (· ≤ ·) := by
  intro x y e
  cases e with
  | inl a =>
    exact ⟨(h _ _ a).1,fun p => DisjointUnionLE.inl ((h _ _ a).2 p)⟩
  | inr a => exact ⟨Iff.rfl,fun p => DisjointUnionLE.inr a⟩

def word (A : Motion Ω) (p : Spin) (x : Ω) (l : List α) :=
  if A.active x then p.turn l else l

@[simp] theorem length (A : Motion Ω) (p : Spin) (x : Ω) (l : List α) :
    (A.word p x l).length = l.length := by by_cases h : A.active x <;> simp [word,h]

theorem nodup (A : Motion Ω) (p : Spin) (x : Ω) {l : List α} (h : l.Nodup) :
    (A.word p x l).Nodup := by
  unfold word
  split
  · exact Spin.nodup _ h
  exact h

@[simp] theorem mem {p : Spin} {x : Ω} {l : List α} {a : α} :
    a ∈ A.word p x l ↔ a ∈ l := by by_cases h : A.active x <;> simp [word,h]

@[simp] theorem word_one (A : Motion Ω) (x : Ω) (l : List α) : A.word 1 x l = l := by
  simp [word]

theorem word_comp (A : Motion Ω) (p q : Spin) (x : Ω) (l : List α) :
    A.word p (A.act q x) (A.word q x l) = A.word (p.trans q) x l := by
  by_cases e : A.active x <;> simp [word,A.stays,e,Spin.twice]

theorem Extends.word {i : Ω → Φ} (h : A.Extends B i) (p : Spin) (x : Ω) (l : List α) :
    B.word p (i x) l = A.word p x l := by
  simp [Motion.word,(h _).1]

#print axioms Compatible.plus
end Motion

end
end SCG.GMT
