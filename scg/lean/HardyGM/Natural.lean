import HardyGM.Clock
import GM.Reserve

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open Hessenberg
namespace Merge
variable {L K : List O}

/-- Separated bounds let the indices be reused while counting the nodes only once. -/
def Piece (k n : ℕ) (a : O) : Prop :=
  ∃ x : F, F.OT x ∧ Buchholz.val x = a ∧ x.count ≤ n ∧ Indices k x

inductive Pieces (k : ℕ) : List O → ℕ → Prop
  | nil : Pieces k [] 0
  | cons {a : O} {L : List O} {n m : ℕ} : Piece k n a → Pieces k L m → Pieces k (a::L) (n+m)

theorem Pieces.append (h : Pieces k L n) (g : Pieces k K d) :
    Pieces k (L++K) (n+d) := by
  induction h with
  | nil => simpa
  | cons a _ ih => rw [Nat.add_assoc]; exact .cons a ih

theorem Pieces.permute (e : L.Perm K) (h : Pieces k L n) : Pieces k K n := by
  induction e generalizing n with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | cons p v => exact .cons p (ih v)
  | swap =>
    cases h with
    | cons p v =>
      cases v with
      | cons q w =>
        rw [Nat.add_left_comm]
        exact .cons q (.cons p w)
  | trans _ _ ih ig => exact ig (ih h)

theorem Pieces.join (h : Pieces k L n) : Piece k n (Hessenberg.val L) := by
  induction h with
  | nil => exact ⟨.nil,F.norm_nil,rfl,le_rfl,trivial⟩
  | cons p _ ih =>
    obtain ⟨x,v,rfl,a,c⟩ := p
    obtain ⟨y,w,m,b,d⟩ := ih
    obtain ⟨z,t,u,e,f,_⟩ := add_cost v w c d
    exact ⟨z,t,u.trans (congrArg (Buchholz.val x + ·) m),f.trans (Nat.add_le_add a b),e⟩

open F

theorem parts {x : F} (h : OT x) (e : Indices k x) :
    Pieces k (terms (Buchholz.val x)) x.count ∧
      ∀ v, OT v → Under v x → ∀ p ∈ terms (Buchholz.val x), p ≤ Buchholz.val v := by
  induction x with
  | nil =>
    rw [Buchholz.val_nil,unique (normal _) .nil (restores 0)]
    exact ⟨.nil,by simp⟩
  | node i a t _ ih =>
    obtain ⟨g,r⟩ := ih h.rest e.2.2
    have w : terms (Buchholz.val (.node i a t)) = Buchholz.val (one i a) :: terms (Buchholz.val t) := by
      refine unique (normal _) (.cons (val_pos i a .nil) (val_principal i a)
        (r _ h.first h.under) (normal _)) ?_
      rw [restores,Hessenberg.val,restores,Buchholz.val_node,Buchholz.val_one]
    rw [w]
    constructor
    · have u : Piece k (one i a).count (Buchholz.val (one i a)) :=
        ⟨_,h.first,rfl,le_rfl,e.1,e.2.1,trivial⟩
      have g' := Pieces.cons u g
      convert g' using 1
      rw [count_node,count_one];omega
    intro v z l p m
    rcases List.mem_cons.mp m with rfl|m
    · exact val_mono h.first z l.1
    exact r v z l.2 _ m

theorem split (h : Named n a) (e : n ≤ k) :
    ∃ d ≤ n, Pieces k (terms a) d := by
  obtain ⟨x,p,rfl,v,z⟩ := h
  exact ⟨_,v,(parts p (z.mono e)).1⟩

end Merge

theorem Named.natural (h : Named n a) (e : Named d b) : Named (n+d) (plus a b) := by
  obtain ⟨r,u,v⟩ := Merge.split h (Nat.le_add_right n d)
  obtain ⟨s,p,q⟩ := Merge.split e (Nat.le_add_left d n)
  obtain ⟨x,l,t,c,g⟩ :=
    (Merge.Pieces.permute (combine_perm (terms a) (terms b)).symm (v.append q)).join
  exact ⟨x,l,t,c.trans (Nat.add_le_add u p),g⟩

theorem Short.natural (h : Short d a) (e : Short d b) : Short (d+1) (plus a b) := by
  apply (Named.natural h e).more
  rw [Nat.pow_succ];omega

#print axioms Named.natural
#print axioms Short.natural

end
end SCG.Hardy
