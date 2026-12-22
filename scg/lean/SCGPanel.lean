import SCGFabricCut

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
/-- Selected cap edges have even left endpoints. -/
structure Panel (n : ℕ) (T : Type) where
  pos : T → Fin n
  even : ∀ i, (pos i).val % 2 = 0
  inj : Function.Injective pos

namespace Panel
variable {T : Type} [Size n] {P : Panel n T} {a : Site n ⊕ T → V} {b : Bool} {x : T}
def col (P : Panel n T) (x : T) (b : Bool) := if b then twin (P.pos x) else P.pos x
def foot (P : Panel n T) (x : T) (b : Bool) : Site n := ((first n,P.col x b),0)

@[simp] theorem col_false (P : Panel n T) (x : T) : P.col x false = P.pos x := rfl
@[simp] theorem col_true (P : Panel n T) (x : T) : P.col x true = twin (P.pos x) := rfl

theorem col_inc (P : Panel n T) (x : T) : (P.col x true).val = (P.pos x).val + 1 := by
  simp [twin,P.even]

theorem col_inj {y : T} {c : Bool} (e : P.col x b = P.col y c) : x = y ∧ b = c := by
  have u := P.even x
  have v := P.even y
  have t := congrArg Fin.val e
  cases b <;> cases c
  · exact ⟨P.inj e,rfl⟩
  · rw [col_inc,col_false] at t; omega
  · rw [col_inc,col_false] at t; omega
  rw [col_inc,col_inc] at t
  exact ⟨P.inj (Fin.ext (by omega)),rfl⟩

def seat (P : Panel n T) : Seat (quad n).graph T where
  reg := (quad n).full
  edge x b := (P.foot x b,2)
  flip := by intro x b; cases b <;> simp [foot]
  sep := by
    intro i j b c e
    exact col_inj (congrArg (fun z : Site n => z.1.2) e)

abbrev graph (P : Panel n T) := P.seat.graph

theorem free {p : Dart (Site n)} (l : (p.1.1.1 ≠ first n ∨ p.1.2 ≠ 0 ∨ p.2 ≠ 2)) :
    P.seat.Free p := by
  intro t b e
  rw [e] at l
  simp [seat,foot] at l

theorem adj {p : Site n} {c : Slot} (h : View P.graph G a)
    (l : p.1.1 ≠ first n ∨ p.2 ≠ 0 ∨ c ≠ 2) :
    G.Adj (a (.inl p)) (a (.inl ((quad n).graph.mate (p,c)).1)) := by
  have v := free (P := P) (p := (p,c)) l
  have t : P.graph.Used (P.seat.old (p,c)) :=
    fun e => (quad n).full.used _ (P.seat.old_inj ((Seat.normal v).symm.trans e))
  have w := h.follow _ t
  change G.mate _ = liftDart a (P.seat.mate (P.seat.old (p,c))) at w
  rw [Seat.normal v] at w
  exact ⟨c,congrArg Prod.fst w⟩

theorem mesh (h : View P.graph G a) : Mesh G (a ∘ Sum.inl) := by
  refine ⟨h.inj.comp Sum.inl_injective,fun r k => adj (p := (r,k)) (c := 0)
    h (Or.inr (Or.inr (by decide))),?_,?_⟩
  · intro i j l k
    have u := adj (p := ((i,j),1)) (c := 2) h (Or.inr (Or.inl (by simp)))
    rw [Quad.edge2,east,next_of_val k] at u
    exact u
  intro i j l k
  have u := adj (p := ((i,j),2)) (c := 2) h (Or.inr (Or.inl (by simp)))
  rw [Quad.edge2,vertical j k] at u
  exact u

theorem incident (h : View P.graph G a) (x : T) (b : Bool) :
    G.mate (a (.inr x),if b then 1 else 0) = (a (.inl (P.foot x b)),2) := by
  have v : P.graph.Used (P.seat.endAt x b) := by
    change P.seat.mate (P.seat.endAt x b) ≠ _
    rw [Seat.entry]
    simp [Seat.old,Seat.endAt]
  exact (h.follow _ v).trans (congrArg (liftDart a) (Seat.entry _ _ _))

#print axioms mesh
#print axioms incident

end Panel

end Cylinder

end
end SCG.Graph
