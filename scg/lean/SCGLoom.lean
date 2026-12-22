import SCGStampClique
import SCGBoardRim

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
/-- A tree of panels with positive link widths and ordered port labels.
The budget also sets the common scale of a family of panels. -/
structure Loom (I L : Type) extends Axis I L where
  budget : I → ℕ
  tag : I → ℕ
  special : I → Bool
  weight : L → ℕ
  port : L → ℕ
  bound : ∀ i, tag i ≤ budget i
  four : ∀ l, 4 ≤ weight l
  fits : ∀ l, weight l ≤ budget (src l)
  same : ∀ l, weight (rev l) = weight l
  number : ∀ l, port l < budget (src l)
  unique : ∀ {l r}, src l = src r → port l = port r → l = r

namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
def Active (A : Loom I L) (i : I) (z : ℕ) (l : L) := A.src l = i ∧ A.port l = z

def slots (A : Loom I L) (i : I) (z : ℕ) :=
  if h : ∃ l, A.Active i z l then A.weight h.choose else 0

theorem slots_at (A : Loom I L) (l : L) :
    A.slots (A.src l) (A.port l) = A.weight l := by
  have h : ∃ r, A.Active (A.src l) (A.port l) r := ⟨l,rfl,rfl⟩
  rw [slots,dif_pos h,A.unique h.choose_spec.1 h.choose_spec.2]

theorem slots_le (A : Loom I L) (i : I) (z : ℕ) : A.slots i z ≤ A.budget i := by
  rw [slots]; split
  · rename_i h
    exact (A.fits _).trans_eq (congrArg A.budget h.choose_spec.1)
  omega

def stamp (A : Loom I L) (i : I) : Stamp (A.budget i) :=
  ((⟨A.tag i,Nat.lt_succ_of_le (A.bound i)⟩,A.special i),fun x => ⟨_,Nat.lt_succ_of_le (A.slots_le i x.val)⟩)

abbrev T (A : Loom I L) (i : I) := (A.stamp i).Ends
abbrev Edge (A : Loom I L) := Σ l, Fin (A.weight l)
abbrev Ch (A : Loom I L) := Σ i, Cord (A.stamp i).chords
abbrev Term (A : Loom I L) := Sigma A.T

def chord (A : Loom I L) (p : A.Ch) : A.Term := ⟨p.1,.inl p.2⟩
def place (A : Loom I L) (l : L) : Fin (A.budget (A.src l)) :=
  ⟨_,A.number l⟩

def wire (A : Loom I L) (l : L) (a : Fin (A.weight l)) : A.Term :=
  ⟨A.src l,.inr ⟨A.place l,Fin.cast (A.slots_at l).symm a⟩⟩

def load (A : Loom I L) : A.Ch ⊕ A.Edge → A.Term
  | .inl p => A.chord p
  | .inr p => A.wire p.1 p.2

def numberOf (A : Loom I L) : A.Term → ℕ
  | ⟨_,.inl _⟩ => 0
  | ⟨_,.inr z⟩ => z.1.val

def serial (A : Loom I L) : A.Term → ℕ
  | ⟨_,.inl _⟩ => 0
  | ⟨_,.inr z⟩ => z.2.val

theorem wire_inj {x : Fin (A.weight l)} {y : Fin (A.weight r)}
    (e : A.wire l x = A.wire r y) : l = r ∧ HEq x y := by
  obtain rfl : l = r := A.unique (congrArg Sigma.fst e) (congrArg A.numberOf e)
  exact ⟨rfl,heq_of_eq (Fin.ext (congrArg A.serial e))⟩

theorem bijective (A : Loom I L) : Function.Bijective A.load := by
  constructor
  · rintro (⟨i,p⟩|⟨l,a⟩) (⟨j,q⟩|⟨r,b⟩) e
    · obtain rfl : i = j := congrArg Sigma.fst e
      have t : p = q := Sum.inl.inj (eq_of_heq (Sigma.mk.inj e).2)
      rw [t]
    · have t : ∀ x : A.Term, A.load (Sum.inl ⟨i,p⟩) = x → (∃ z, x.2 = Sum.inl z) := by
        rintro _ rfl; exact ⟨_,rfl⟩
      obtain ⟨_,false_eq⟩ := t _ e
      cases false_eq
    · have t : ∀ x : A.Term, A.load (Sum.inl ⟨j,q⟩) = x → (∃ z, x.2 = Sum.inl z) := by
        rintro _ rfl; exact ⟨_,rfl⟩
      obtain ⟨_,false_eq⟩ := t _ e.symm
      cases false_eq
    exact congrArg Sum.inr (Sigma.ext (wire_inj e).1 (wire_inj e).2)
  rintro ⟨i,x|⟨z,q⟩⟩
  · exact ⟨.inl ⟨i,x⟩,rfl⟩
  have a : ∃ l, A.Active i z.val l := by
    by_contra e
    have u : q.val < A.slots i z.val := q.isLt
    rw [slots,dif_neg e] at u
    omega
  obtain ⟨l,u,v⟩ := a
  subst i
  obtain rfl : A.place l = z := Fin.ext v
  let w : Fin (A.weight l) := Fin.cast (A.slots_at l) q
  refine ⟨.inr ⟨l,w⟩,?_⟩
  have eq : Fin.cast (A.slots_at l).symm w = q := Fin.ext rfl
  exact congrArg (fun t : Fin (A.slots (A.src l) (A.port l)) =>
    (⟨A.src l,.inr ⟨A.place l,t⟩⟩ : A.Term)) eq

#print axioms bijective

end Loom

end
end SCG.Graph
