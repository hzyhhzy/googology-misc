import SCGAxis
import Mathlib.Data.Fintype.Sum

/-! Unfold a finite-branching grammar with a decreasing natural measure
into a finite tree of occurrences. Copies are separate occurrences. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {C : Type} {E : C → Type} [∀ c, Fintype (E c)]

structure Unfolding {C : Type} (E : C → Type) [∀ c, Fintype (E c)] where
  next : ∀ c, E c → C
  rank : C → ℕ
  decrease : ∀ c u, rank (next c u) < rank c
  thin : C → Prop

namespace Unfolding
variable {T : Unfolding E} {x y z : C}

inductive Road (T : Unfolding E) (x : C) : C → Type where
  | root : Road T x x
  | step {y : C} (p : Road T x y) (a : E y) : Road T x (T.next y a)

abbrev Pos (T : Unfolding E) (x : C) := Sigma (T.Road x)

def start (T : Unfolding E) (x : C) : T.Pos x := ⟨x,.root⟩
abbrev Branch (T : Unfolding E) (x : C) := Σ p : T.Pos x, E p.1

def child (p : T.Pos x) (a : E p.1) : T.Pos x := ⟨T.next p.1 a,.step p.2 a⟩

theorem child_ne (p : T.Pos x) (a : E p.1) : child p a ≠ p :=
  fun e => (T.decrease _ _).ne (congrArg T.rank (congrArg Sigma.fst e))

theorem cases_pos (p : T.Pos x) : p = T.start x ∨ ∃ q a, p = child q a := by
  obtain ⟨z,r⟩ := p
  cases r with
  | root => exact Or.inl rfl
  | @step y p a => exact Or.inr ⟨⟨y,p⟩,a,rfl⟩

def pred : T.Pos x → Option (T.Branch x)
  | ⟨_,.root⟩ => none
  | ⟨_,.step p a⟩ => some ⟨⟨_,p⟩,a⟩

@[simp] theorem pred_child (p : T.Pos x) (a : E p.1) : pred (child p a) = some ⟨p,a⟩ := rfl
@[simp] theorem pred_start (T : Unfolding E) (x : C) : pred (T.start x) = none := rfl
@[simp] theorem child_ne_start (p : T.Pos x) (a : E p.1) : child p a ≠ T.start x :=
  fun e => by have h := congrArg pred e; simp at h

theorem child_inj {p q : T.Pos x} {a : E p.1} {b : E q.1} (e : child p a = child q b) :
    (⟨p,a⟩ : T.Branch x) = ⟨q,b⟩ := Option.some.inj (congrArg pred e)

def Road.size : {y : C} → T.Road x y → ℕ
  | _, .root => 0
  | _, .step p _ => p.size + 1

abbrev len (p : T.Pos x) := p.2.size

@[simp] theorem len_child (p : T.Pos x) (a : E p.1) : len (child p a) = len p + 1 := rfl

theorem Road.limit (p : T.Road x y) : p.size + T.rank y ≤ T.rank x := by
  induction p with
  | root => simp [size]
  | @step y p a ih =>
    have := T.decrease y a
    simp only [size]
    omega

theorem bounded (T : Unfolding E) (x : C) (n : ℕ) : Finite {p : T.Pos x // len p ≤ n} := by
  induction n with
  | zero =>
    have eq (p : {p : T.Pos x // len p ≤ 0}) : p.val = T.start x := by
      have h := p.property
      rcases cases_pos p.val with e|⟨q,a,e⟩
      · exact e
      rw [e,len_child] at h
      omega
    exact Finite.of_injective (fun _ => ()) (fun p q _ => Subtype.ext ((eq p).trans (eq q).symm))
  | succ n ih =>
    let U := {p : T.Pos x // len p ≤ n}
    letI : Finite U := ih
    letI : Fintype U := Fintype.ofFinite _
    let f : Unit ⊕ (Σ p : U, E p.val.1) → {p : T.Pos x // len p ≤ n+1} := Sum.elim
      (fun _ => ⟨T.start x,Nat.zero_le _⟩)
      (fun a => ⟨child a.1.val a.2,Nat.succ_le_succ a.1.property⟩)
    apply Finite.of_surjective f
    rintro ⟨p,hp⟩
    rcases cases_pos p with rfl|⟨q,b,rfl⟩
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr ⟨⟨q,Nat.le_of_succ_le_succ hp⟩,b⟩,rfl⟩

instance (T : Unfolding E) (x : C) : Fintype (T.Pos x) := by
  haveI := T.bounded x (T.rank x)
  haveI : Finite (T.Pos x) := by
    apply Finite.of_surjective (fun p : {p : T.Pos x // len p ≤ T.rank x} => p.val)
    intro p
    exact ⟨⟨p,le_trans (Nat.le_add_right _ _) p.2.limit⟩,rfl⟩
  exact Fintype.ofFinite _

#print axioms bounded
end Unfolding
end
end SCG.Graph
