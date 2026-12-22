import SCGSchemeSim

namespace SCG.Graph
noncomputable section
open Pattern
open scoped Classical
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X}
namespace Scheme
variable {T : Scheme D} {a b c d : A} {k l : ℕ} {s t : Pattern A}
structure Recipe (D : Kit X) where
  edge : A → ℕ → A → Prop
  size : A → ℕ × ℕ
  small : ∀ {a k b}, edge a k b → Prod.Lex (· < ·) (· < ·) (size b) (size a)
  port : ∀ {a k b}, edge a k b → D.openAt a k
  func : ∀ {a k b c}, edge a k b → edge a k c → b = c

namespace Recipe
variable (P : Recipe D)
abbrev OptionAt (a : A) := {p : ℕ × A // P.edge a p.1 p.2}

instance finite (a : A) : Fintype (P.OptionAt a) := by
  let f : P.OptionAt a → X a := fun e => D.pin a e.val.1
  have h : Function.Injective f := by
    rintro ⟨⟨i,b⟩,m⟩ ⟨⟨j,c⟩,n⟩ eq
    obtain rfl : i = j := D.distinguish a i j (P.port m) (P.port n) eq
    exact Subtype.ext (Prod.ext rfl (P.func m n))
  letI := Finite.of_injective f h
  exact Fintype.ofFinite _

def depth (a : A) : ℕ :=
  Finset.univ.sup fun e : P.OptionAt a => depth e.val.2 + 1
termination_by P.size a
decreasing_by exact P.small e.property

theorem decreases (h : P.edge a k b) : P.depth b < P.depth a := by
  conv => rhs; rw [depth]
  exact Finset.le_sup (s := Finset.univ) (f := fun e : P.OptionAt a => P.depth e.val.2 + 1)
    (Finset.mem_univ (⟨(k,b),h⟩ : P.OptionAt a))

def scheme : Scheme D := ⟨P.edge,P.depth,P.decreases,P.port,P.func⟩

#print axioms scheme
end Recipe

end Scheme
end
end SCG.Graph
