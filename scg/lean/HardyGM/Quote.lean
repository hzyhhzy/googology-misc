import HardyGM.Placements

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

open Costs
namespace Costs
variable {u₀ : Credit} {I J : Type} {D : Family P I} {time z L : I → ℕ}
  {C C' : Roster P A} {V : Roster P B} {F G : Fare}
  {w : Lane} {X : I → A} {Y : J → B}


structure Draw (D : Family P I) (X : I → A) (C : Roster P A)
    (m : ℕ) (time L z : I → ℕ) : Prop where
  on : ∀ s x, D.on s x → (C.part (time x) (z x) (L x)).on s (X x)
  pos : ∀ x, 0 < L x
  size : ∀ s x, D.on s x → m ≤ z x
  clock : OrderedSize time z

def Check (C : Roster P A) (R : A → A → Prop) (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) :=
  ∀ {k} {Q : Frame k} (f : Base P Q) {I : Type} (X : I → A) (D : Family Q I)
    {N : Q.Pt → ℕ} {w : Lane} {c i : ℕ} {time L z : I → ℕ},
    Ready F Q N w c → Active u₀ w c i → (∀ s, M (f.atP s) ≤ N s) →
    Draw D X (C.pull f) (F.initial w.top) time L z →
    Posted w c D (Records (fun x y => R (X x) (X y)) time) N (i+F.steps) (priceBy F z L)

theorem Check.pull (h : Check C R M u₀ F) (f : Base P Q) :
    Check (C.pull f) R (M ∘ f.atP) u₀ F :=
  fun g => h (f.thenBase g)

theorem Check.sub (h : Check C R M u₀ F)
    (a : ∀ t z L s x, (C'.part t z L).on s x → (C.part t z L).on s x) :
    Check C' R M u₀ F := by
  intro k Q f I X D N w c i time L z b d m e
  exact h f X D b d m ⟨fun _ _ v => a _ _ _ _ _ (e.on _ _ v),e.pos,e.size,e.clock⟩

def revise (F : Fare) (size gain : Amplifier) : Fare where
  margin := F.margin
  steps := F.steps
  initial := F.initial
  gain := ⟨⟨fun z => F.gain (size z) * gain z,
    fun _ _ h => Nat.mul_le_mul (F.gain.mono (size.mono h)) (gain.mono h),
    fun _ => Nat.mul_pos (F.gain.pos _) (gain.pos _)⟩,(F.gain.tame.comp size.tame).mul gain.tame⟩

theorem Check.map (a : Check V S M u₀ F) (size gain : Amplifier)
    (large : ∀ n, n ≤ size n) (U : A → B → Prop)
    (exists_rep : ∀ t z L s x, (C.part t z L).on s x →
      ∃ y, (V.part t (size z) (gain z*L)).on s y ∧ U x y)
    (back : ∀ x x' y y', U x y → U x' y' → S y y' → R x x') :
    Check C R M u₀ (revise F size gain) := by
  intro k Q f I X D N w c i time L z b d m e
  let E : Family Q (I × B) := {
    on s p := D.on s p.1 ∧
      (V.part (time p.1) (size (z p.1)) (gain (z p.1)*L p.1)).on (f.atP s) p.2 ∧ U (X p.1) p.2
    grow h u := ⟨D.grow h u.1,(V.part _ _ _).grow (f.mono h) u.2.1,u.2.2⟩ }
  have r : Draw E Prod.snd (V.pull f) (F.initial w.top) (time ∘ Prod.fst)
      (fun p => gain (z p.1)*L p.1) (fun p => size (z p.1)) :=
    ⟨fun _ _ v => v.2.1,fun _ => Nat.mul_pos (gain.pos _) (e.pos _),
      fun _ _ v => (e.size _ _ v.1).trans (large _),(e.clock.pre Prod.fst).post size.mono large⟩
  have h := a f _ E ⟨b.seen,b.room,b.start,b.seed⟩ d m r
  refine h.represent (fun x y => y.1 = x ∧ U (X x) y.2) ?_ ?_
  · intro s x v
    obtain ⟨y,p,u⟩ := exists_rep _ _ _ _ _ (e.on s x v)
    exact ⟨(x,y),⟨v,p,u⟩,⟨rfl,u⟩,(Nat.mul_assoc (F.gain (size (z x))) (gain (z x)) (L x)).ge⟩
  rintro _ _ ⟨x,u⟩ ⟨y,v⟩ ⟨rfl,p⟩ ⟨rfl,q⟩ r
  exact Or.imp (back _ _ _ _ p q) id r

theorem Uniform.revise {F : ℕ → Fare} {size gain : ℕ → Amplifier}
    (h : Uniform F) (u : TameOn size) (v : TameOn gain) :
    Uniform (fun p => Costs.revise (F p) (size p) (gain p)) :=
  by
    refine ⟨h.margin,h.steps,h.initial,?_⟩
    obtain ⟨f,r,d⟩ := h.gain
    obtain ⟨g,y,b⟩ := u
    obtain ⟨h',z,e⟩ := v
    exact ⟨_,(r.comp (Tame.var.max y)).mul z,fun p t n i j =>
      Nat.mul_le_mul (d _ _ _ (i.trans (le_max_left ..)) ((b _ _ _ i j).trans (le_max_right ..)))
        (e _ _ _ i j)⟩

end Costs
#print axioms Costs.Check.map
#print axioms Costs.Uniform.revise
end
end SCG.Hardy
