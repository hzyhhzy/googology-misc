import HardyGM.Direct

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

open TreesOf
namespace Costs
variable {F G : Fare} {U V : ℕ → Fare} {u v : Amplifier} {K : ℕ → ℕ}

variable {u₀ : Credit} {I : Type} {D : Family P I} {time z L : I → ℕ}
  {C C' : Roster P A} {w : Lane} {X : I → A}

/-- The clock and the admissible price are attached to an occurrence,
    even if the same painting occurs again at a different price. -/
structure Slip (A : Type) where
  val : A
  time : ℕ
  price : ℕ
  clock : 0 < time
  pos : 0 < price

def ledger (C : Roster P A) : Family P (Slip A) where
  on s x := ∃ z, (C.part x.time z x.price).on s x.val
  grow := by rintro s t x h ⟨z,r⟩;exact ⟨z,(C.part _ _ _).grow h r⟩

def prepaid (C : Roster P A) (g : ℕ → ℕ) : Roster P A where
  all := C.all
  part t z L := {
    on s x := ∃ m > 0, g t*m ≤ L ∧ (C.part t z m).on s x
    grow := by rintro s u x h ⟨i,v,b,w⟩;exact ⟨i,v,b,(C.part _ _ _).grow h w⟩ }
  forget := by rintro t z L s x ⟨m,u,i,v⟩;exact C.forget v
  more := by
    rintro t z L z' L' a b s x ⟨m,u,w,v⟩
    exact ⟨m,u,w.trans b,C.more a le_rfl v⟩

abbrev relates (R : A → A → Prop) :=
  Records (fun x y : Slip A => R x.val y.val) Slip.time

abbrev Invoice (C : Roster P A) (R : A → A → Prop) (M : P.Pt → ℕ) (γ : O)
    (c : ℕ) (k : ℕ → ℕ) :=
  Priced (ledger C) (relates R) γ M c (fun x => k x.time*x.price)

variable {u' v' : ℕ → ℕ}

theorem paid_slip (h : Priced (ledger C) (relates R) u₀.rank M u₀.reserve
    (fun x => c+u' x.time*x.price)) (p : ∀ t, c+u' t ≤ v' t) :
    Check (prepaid C v') R M u₀ Rotated.blank := by
  intro k Q f I X D N w d i time L z e a m b
  have r := a.transfer f m h
  change Priced D (Records (fun x y => R (X x) (X y)) time) (w.step i) N (w.setup d i) (priceBy Rotated.blank z L)
  refine r.represent (fun x y => X x = y.val ∧ time x = y.time) ?_ ?_
  · intro s x v
    obtain ⟨l,q,g,y⟩ := b.on _ _ v
    refine ⟨⟨X x,time x,l,b.clock.positive _,q⟩,⟨z x,y⟩,⟨rfl,rfl⟩,?_⟩
    change c+u' (time x)*l ≤ 1*L x
    rw [one_mul]
    refine le_trans ?_ ((Nat.mul_le_mul_right l (p (time x))).trans g)
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ q) _
  rintro x y t u ⟨g,l⟩ ⟨h',b⟩ v
  exact Or.imp (fun r => by change R (X x) (X y);rw [g,h'];exact r)
    (fun r => by rw [l,b]; exact r) v

theorem Invoice.simple (h : Invoice C R M γ c u') (p : ∀ t, u' t ≤ v' t)
    (q : γ ≤ u₀.rank) (r : c ≤ u₀.reserve) :
    Check (prepaid C v') R M u₀ Rotated.blank := by
  refine fun {k Q} f => paid_slip (C := C) (R := R) (u' := u') (v' := v') (c := 0)
    ?_ (fun t => by simpa using p t) f
  simpa using h.enlarge q r

theorem Invoice.imported {f : Base P Q}
    (h : Invoice C R M γ c u') (q : Cargo f M N δ) (l : γ ≤ δ)
    (p : ∀ t, c+u' t ≤ v' t) :
    Check ((prepaid C v').pull f) R N u₀ Rotated.blank := by
  have a := (Cargo.use f q h l).priced.enlarge
    (show Λ ≤ max Λ u₀.rank from le_max_left ..) (Nat.zero_le u₀.reserve)
  intro k' P' g I X D M' w d i time L z e v m b
  have u : Active ⟨max Λ u₀.rank,u₀.reserve⟩ w d i :=
    ⟨max_le (w.largeAt i) v.low,v.budget⟩
  exact paid_slip (C := C.pull f) (R := R) (u' := u') (v' := v')
    (u₀ := ⟨max Λ u₀.rank,u₀.reserve⟩) a p g X D e u m b

end Costs
#print axioms Costs.Invoice.imported
#print axioms Costs.Invoice.simple

end
end SCG.Hardy
