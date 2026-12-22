import SCGConnected

/-! An incidence description of open pieces. A wire remains an individual
object even when several wires have the same pair of endpoints. -/
namespace SCG
structure Incidence (X E : Type) where
  node : Set X
  wire : Set E
  pin : X → E → Prop
  active : ∀ {x p}, x ∈ node → pin x p → p ∈ wire
end SCG

namespace SCG.Incidence
noncomputable section
open scoped Classical
variable {X Y Z E F H I J : Type}
  {A : Incidence X E} {B : Incidence Y F} {C : Incidence Z H}
  {f : X → Y} {g : Y → Z} {i : I} {j : J}
  {x : X} {y : Y} {p p' : E} {q q' : F}


def free (A : Incidence X E) (B : Incidence Y F) (f : X → Y) :=
  B.node \ (f '' A.node)

def through (B : Incidence Y F) (s : Set Y) (q r : F) : Prop :=
  ∃ y ∈ s, B.pin y q ∧ B.pin y r

theorem through.symm {s : Set Y} (h : B.through s q q') : B.through s q' q := by
  obtain ⟨y,m,u,v⟩ := h
  exact ⟨y,m,v,u⟩

structure Model (A : Incidence X E) (B : Incidence Y F) (f : X → Y) where
  point : ∀ {x}, x ∈ A.node → f x ∈ B.node
  inj : Set.InjOn f A.node
  net : E → Set F
  lives : ∀ {p q}, q ∈ net p → p ∈ A.wire ∧ q ∈ B.wire
  apart : ∀ {p p' q}, q ∈ net p → q ∈ net p' → p = p'
  joined : ∀ {p}, p ∈ A.wire → Joined (B.through (A.free B f)) (net p)
  atPin : ∀ {x p}, x ∈ A.node → A.pin x p → ∃ q ∈ net p, B.pin (f x) q

def Fits (A : Incidence X E) (B : Incidence Y F) := ∃ f, Nonempty (Model A B f)

namespace Model

def identity (A : Incidence X E) : Model A A id where
  point x := x
  inj := Set.injOn_id _
  net p := {q | p ∈ A.wire ∧ q = p}
  lives := by rintro p _ ⟨m,rfl⟩; exact ⟨m,m⟩
  apart h k := h.2.symm.trans k.2
  joined := by
    intro p h
    simp only [h,true_and]
    exact Joined.single _
  atPin h k := ⟨_,⟨A.active h k,rfl⟩,k⟩

theorem avoid (a : Model A B f) (b : Model B C g) (h : y ∈ A.free B f) :
    g y ∈ A.free C (g ∘ f) := by
  refine ⟨b.point h.1,?_⟩
  rintro ⟨x,d,e⟩
  exact h.2 ⟨x,d,b.inj (a.point d) h.1 e⟩

def comp (a : Model A B f) (b : Model B C g) : Model A C (g ∘ f) where
  point h := b.point (a.point h)
  inj := fun _ h _ k e => a.inj h k (b.inj (a.point h) (a.point k) e)
  net p := Joined.region b.net (a.net p)
  lives := by rintro _ _ ⟨_,h,k⟩; exact ⟨(a.lives h).1,(b.lives k).2⟩
  apart := by
    rintro _ _ _ ⟨q,h,k⟩ ⟨r,m,n⟩
    obtain rfl := b.apart k n
    exact a.apart h m
  joined := by
    intro p hp
    apply (a.joined hp).combine
    · intro q h
      apply (b.joined (a.lives h).2).mono
      rintro i _ j _ ⟨z,⟨u,v⟩,o,l⟩
      refine Or.inr ⟨z,⟨u,?_⟩,o,l⟩
      rintro ⟨x,k,e⟩
      exact v ⟨f x,a.point k,e⟩
    · rintro q _ q' _ ⟨y,h,u,v⟩
      obtain ⟨i,r,k⟩ := b.atPin h.1 u
      obtain ⟨l,m,n⟩ := b.atPin h.1 v
      exact ⟨i,r,l,m,Or.inr ⟨g y,a.avoid b h,k,n⟩⟩
  atPin := by
    intro x p h u
    obtain ⟨q,k,l⟩ := a.atPin h u
    obtain ⟨r,m,n⟩ := b.atPin (a.point h) l
    exact ⟨r,⟨_,k,m⟩,n⟩

end Model

theorem Fits.trans (a : A.Fits B) (b : B.Fits C) : A.Fits C := by
  obtain ⟨_,⟨l⟩⟩ := a
  obtain ⟨_,⟨r⟩⟩ := b
  exact ⟨_,⟨l.comp r⟩⟩

#print axioms Model.comp

end
end SCG.Incidence
