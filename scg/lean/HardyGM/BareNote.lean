import HardyGM.BarePage
import HardyGM.Conjunction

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Set TreesOf Costs PaintCost
namespace BareRate
variable {S I Ω : Type} [Preorder Ω] [TopologicalSpace S]
  {hS : IsSurface S} {hc : ConnectedSpace S} {Φ : GM19.Frame S}
  {Γ Γ' : GM19.Painting S} {A : Motion Ω} {q₀ : Ω} {w : Lane} {m : ℕ}
  {Y U : Family P (Stamped Ω)} {value h₀ : Stamped Ω → ℕ}
  {D : Family P I} {time L z : I → ℕ} {F : Fare}

open Wallet
variable {G : ℕ → Fare} {fixed : Bool}
  {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}

variable {R R' : I → I → Prop}
  {J : Type} [Finite J] {gain : I → ℕ}

theorem notes (v : Shown P M w.start c) (l : j ≤ w.top) (y : 2 ≤ c)
    (p : Posted w c Y (Stamped.rel (· ≤ ·)) M i value)
    (r : Posted w c D (Records R time) M n gain)
    (k : i+2 ≤ n) (b : Nat.card J ≤ m)
    (φ : I → J → Ω) (sign : I → J → Prop)
    (u : ∀ s x, D.on s x → ∀ t, Y.on s (time x,φ x t) ∧
      max (value (time x,φ x t)) 4 + 8 ≤ gain x)
    (back : ∀ x z, R x z → (∀ t, φ x t ≤ φ z t ∧ sign x t = sign z t) → R' x z) :
    Posted w c D (Records R' time) M (n+m) (fun x => gain x+8*m) := by
  let T (t : J) (x z : I) := φ x t ≤ φ z t ∧ sign x t = sign z t
  have q : ∀ t, Posted w c D (Records (T t) time) M n gain := by
    intro t
    have a := Posted.finite (i := i) v l (by simpa using y : Fintype.card Bool ≤ c)
      (allOf P Bool) Eq (fun _ => rfl)
    refine (Posted.up (Posted.product v l (Posted.up p (Nat.le_succ _)) a) k).rename
      (fun x => ((time x,φ x t),decide (sign x t)))
      (fun _ _ d => ⟨(u _ _ d t).1,trivial⟩) (fun _ _ d => (u _ _ d t).2) ?_
    intro s x z _ _ g
    rcases Nat.lt_or_ge (time x) (time z) with e|e
    · refine Or.inl ⟨Stamped.value g.1 e,?_⟩
      have e' : decide (sign x t) = decide (sign z t) := g.2
      exact propext (by simpa using e')
    exact Or.inr e
  have g := Posted.meet_all (T := T) (R := Records R' time) v l r q b
    (fun _ _ h q => h.imp_left (fun e => back _ _ e q))
  exact g.rename id (fun _ _ d => d) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => h.elim id Or.inr)

end BareRate
#print axioms BareRate.notes

end
end SCG.Hardy
