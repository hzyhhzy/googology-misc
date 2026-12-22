import GM.Pins

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}


namespace Pins
variable {N : ℕ} {q : α ⊕ α} {v : List (α ⊕ α)} {e : Set S}
  {z : ColouredPainting χ'} {q' : β ⊕ β} {u : List (β ⊕ β)}

def sound (χ : ColourScheme S α) (v : List (α ⊕ α)) (x : α ⊕ α) :=
  ∀ q ∈ v, ¬ insideRel χ q x

def erase (T : Palette P χ) (v : List (α ⊕ α)) : Palette P χ where
  main := T.main.subset (sound χ v)
  rim := T.rim

structure Budget (T : Palette P χ) (v : List (α ⊕ α)) : Prop where
  funded : Funded highCharge T
  legal : Allowed χ v
  clean : Nonempty (Critical (erase T v))

theorem Budget.pull (b : Budget T v) (f : Base P Q) : Budget (T.pull f) v :=
  ⟨b.funded.pull f,b.legal,⟨b.clean.some.pull f⟩⟩

def Budget.initial (b : Budget T []) : Critical T := by
  let p := b.clean.some
  exact ⟨fun s t z w a e => p.binary s t z w ⟨a,by simp [sound]⟩ ⟨e,by simp [sound]⟩,
    p.ternary.weak (fun _ _ a => ⟨a,by simp [sound]⟩)⟩

/-- Simultaneous transport of a list of rare markers and of their
purged ternary alphabet. No extra copy of the alphabet is made. -/
structure Recode (χ : ColourScheme S α) (χ' : ColourScheme S' β) (map : α ⊕ α → β ⊕ β) where
  two : α → β
  three : α → β
  inj2 : Function.Injective two
  inj3 : Function.Injective three
  left : ∀ a, map (.inl a) = .inl (two a)
  right : ∀ a, map (.inr a) = .inr (three a)
  old₂ : χ'.Ω2 = χ.Ω2.map two inj2
  old₃ : χ'.Ω3 = χ.Ω3.map three inj3

namespace Recode
variable {map : α ⊕ α → β ⊕ β} (r : Recode χ χ' map)
include r

theorem le₂ {x y} : χ'.Ω2.le (r.two x) (r.two y) ↔ χ.Ω2.le x y := by
  rw [r.old₂]
  constructor
  · rintro ⟨a,b,h,u,k⟩
    rwa [r.inj2 h,r.inj2 u]
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem le₃ {x y} : χ'.Ω3.le (r.three x) (r.three y) ↔ χ.Ω3.le x y := by
  rw [r.old₃]
  constructor
  · rintro ⟨a,b,h,u,k⟩
    rwa [r.inj3 h,r.inj3 u]
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem legal (a : Allowed χ v) : Allowed χ' (v.map map) := by
  intro x hx
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp hx
  have i := a _ m
  cases q with
  | inl q =>
    rw [r.left]
    change _ ∈ χ'.Ω2.E
    rw [r.old₂]; exact mem_image_of_mem _ i
  | inr q =>
    rw [r.right]
    change _ ∈ χ'.Ω3.E
    rw [r.old₃]; exact mem_image_of_mem _ i

theorem mono {a b} (l : insideRel χ a b) : insideRel χ' (map a) (map b) := by
  cases l with
  | left h => rw [r.left,r.left]; exact .left (r.le₂.mpr h)
  | right h => rw [r.right,r.right]; exact .right (r.le₃.mpr h)

theorem back {a} (h : sound χ' (v.map map) (map a)) : sound χ v a :=
  fun _ i l => h _ (List.mem_map_of_mem i) (r.mono l)

def transfer (g : Critical (erase T v))
    (h : ∀ s a, T'.main.on s a → ∃ b, T.main.on s b ∧ map b = a) :
    Critical (erase T' (v.map map)) := by
  have u : ∀ s a, (erase T' (v.map map)).main.on s a →
      ∃ b, (erase T v).main.on s b ∧ map b = a := by
    rintro s a ⟨e,i⟩
    obtain ⟨b,d,rfl⟩ := h _ _ e
    exact ⟨b,⟨d,r.back i⟩,rfl⟩
  have left : ∀ s a, (erase T' (v.map map)).bin.on s a →
      ∃ b, (erase T v).bin.on s b ∧ r.two b = a := by
    intro s a e
    obtain ⟨b,d,l⟩ := u s _ e
    cases b with
    | inl b => rw [r.left] at l; exact ⟨_,d,Sum.inl.inj l⟩
    | inr b => rw [r.right] at l; contradiction
  constructor
  · intro s t a b i j
    obtain ⟨c,z,rfl⟩ := left _ _ i
    obtain ⟨d,w,rfl⟩ := left _ _ j
    exact r.le₂.mpr (g.binary s t c d z w)
  refine (g.ternary.send r.inj3 (fun _ => True) (S := χ'.Ω3.le)
    (fun _ _ _ _ z => r.le₃.mpr z)).weak ?_
  intro s a e
  obtain ⟨b,d,l⟩ := u s _ e
  cases b with
  | inl b => rw [r.left] at l; contradiction
  | inr b => rw [r.right] at l; exact ⟨_,d,trivial,Sum.inr.inj l⟩

end Recode

#print axioms Recode.transfer

end Pins

end Paint

end
end SCG.GMT
