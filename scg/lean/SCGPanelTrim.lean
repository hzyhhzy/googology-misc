import SCGWall

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
namespace Panel
variable {T : Type} [Size n] {P : Panel n T} {a : Site n ⊕ T → V} {b : Bool} {x : T}
def Sorted (P : Panel n T) (c : List T) :=
  c.Pairwise (fun i j => P.pos i < P.pos j)

def pairs (P : Panel n T) (a : Site n ⊕ T → V) (x : T) : List (Dart V) :=
  [(a (.inl (P.foot x false)),2),(a (.inl (P.foot x true)),2)]

def trail (P : Panel n T) (a : Site n ⊕ T → V) (c : List T) := c.flatMap (P.pairs a)

variable {l : List (Fin n)} {c : List T} {i j : Fin n}

omit [Size n] in
theorem Sorted.nd (u : P.Sorted c) : c.Nodup :=
  List.Pairwise.imp (fun h e => ne_of_lt h (congrArg P.pos e)) u

omit [Size n] in
theorem Sorted.head (u : P.Sorted c) (v : x ∈ c) (s : ∀ y ∈ c, P.pos x ≤ P.pos y) :
    ∃ t, c = x::t := by
  cases c with
  | nil => simp at v
  | cons y t =>
    rcases List.mem_cons.mp v with rfl|m
    · exact ⟨_,rfl⟩
    exact (not_lt.mpr (s y (by simp)) ((List.pairwise_cons.mp u).1 _ m)).elim

theorem absent (h : View P.graph G a) (m : i.val % 2 = 0) (e : i.val + 1 = j.val)
    (u : ¬∃ x, P.pos x = i) :
    G.mate (dart a (first n) i 0) = dart a (first n) j 0 := by
  have f : P.seat.Free (((first n,i),0),2) := by
    intro x b k
    have w : i = P.col x b := congrArg (fun p : Dart (Site n) => p.1.1.2) k
    cases b
    · exact u ⟨_,w.symm⟩
    have v := congrArg Fin.val w
    rw [P.col_inc] at v
    have := P.even x
    omega
  have g := edge h f
  rw [Quad.edge2,cap,Pairs.twin_eq e m] at g
  exact g

omit [Size n] in
theorem trim_tail (m : i.val % 2 = 0) (e : i.val + 1 = j.val)
    (w : (i::j::l).Pairwise (· < ·)) (z : P.pos x = i)
    {t : List T} (k : P.Sorted (x::t))
    (p : ∀ y, y ∈ x::t ↔ P.pos y ∈ i::j::l) : ∀ y, y ∈ t ↔ P.pos y ∈ l := by
  intro y
  have g : P.pos y ≠ j := by have := P.even y; intro h; rw [h] at this; omega
  by_cases h : y = x
  · subst y
    rw [z]
    exact iff_of_false (List.nodup_cons.mp k.nd).1
      (fun v => lt_irrefl _ ((List.pairwise_cons.mp w).1 _ (List.mem_cons_of_mem j v)))
  have n : P.pos y ≠ i := fun t => h (P.inj (t.trans z.symm))
  simpa [h,g,n] using p y

variable [Fintype V]

theorem trim (h : View P.graph G a) (u : Pairs l) (w : l.Pairwise (· < ·))
    (k : P.Sorted c) (p : ∀ x, x ∈ c ↔ P.pos x ∈ l)
    {s : Set V} {rest : List (Dart V)}
    (d : G.Sheet s (northSide a (first n) l ++ rest)) : G.Sheet s (P.trail a c ++ rest) := by
  induction u generalizing c rest with
  | nil =>
    have t : c = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [p])
    subst c
    exact d
  | @add i j l m e _ ih =>
    have so := (List.pairwise_cons.mp (List.pairwise_cons.mp w).2).2
    by_cases q : ∃ x, P.pos x = i
    · obtain ⟨x,z⟩ := q
      have l0 : x ∈ c := (p x).mpr (by simp [z])
      have l1 (y) (g : y ∈ c) : P.pos x ≤ P.pos y := by
        rw [z]
        rcases List.mem_cons.mp ((p y).mp g) with l|l
        · exact l.ge
        exact ((List.pairwise_cons.mp w).1 _ l).le
      obtain ⟨t,rfl⟩ := k.head l0 l1
      have sub := trim_tail m e w z k p
      have v : G.Sheet s (P.pairs a x ++ (northSide a (first n) l ++ rest)) := by
        simpa [northSide,pairs,dart,foot,z,Pairs.twin_eq e m] using d
      have r := v.rotate
      rw [List.append_assoc] at r
      have o := ih so (List.pairwise_cons.mp k).2 sub r
      rw [← List.append_assoc] at o
      simpa [trail] using o.rotate
    have sub (x) : x ∈ c ↔ P.pos x ∈ l := by
      have g : P.pos x ≠ j := by have := P.even x; intro h; rw [h] at this; omega
      simpa [g,show P.pos x ≠ i from fun t => q ⟨_,t⟩] using p x
    exact ih so k sub (Sheet.fold_one (by exact d) (absent h m e q))

#print axioms trim

end Panel

end Cylinder

end
end SCG.Graph
