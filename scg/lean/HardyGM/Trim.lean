import HardyGM.Funding
import GM.SideDrop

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

namespace Pool
variable {I J : Type} {L : Slots P I}

def trim (Y : Family P (Stamped A)) (R : A → A → Prop) (t : ℕ) (v : Option A) :=
  Y.subset (fun z => t < z.1 ∧ ∀ a, v = some a → ¬R a z.2)

theorem split [Finite J] (Y : I → Family P (Stamped A)) (R : I → A → A → Prop)
    (f : I → Stamped A → ℕ)
    (pay : ∀ i, Metered (Y i) (Stamped.rel (R i)) M d (f i) (L.cost i))
    (i : I) (g : J → I) (inj : ∀ x y, g x = g y → g x ≠ i → x = y)
    (t v : ℕ) (lab : J → Option A)
    (p : ∀ z, g z = i → ∃ a, (Y (g z)).on s (t,a) ∧ f (g z) (t,a) ≤ v ∧ lab z = some a) :
    ∃ K : Slots (future s) J, K.value < L.value ∧
      ∀ z, Metered (trim ((Y (g z)).pull (forgetState s)) (R (g z)) t (lab z))
        (Stamped.rel (R (g z))) (carryTo M s (d+v)) d (f (g z)) (K.cost z) := by
  have q : ∀ z, ∃ a, (g z ≠ i → a = L.cost (g z)) ∧ (g z = i → a < L.cost i) ∧
      Metered (trim ((Y (g z)).pull (forgetState s)) (R (g z)) t (lab z))
        (Stamped.rel (R (g z))) (carryTo M s (d+v)) d (f (g z)) a := by
    intro z
    by_cases l : g z = i
    · obtain ⟨y,e,b,h⟩ := p z l
      obtain ⟨a,u,r⟩ := (pay (g z)).next e (Nat.add_le_add_left b d)
      refine ⟨a,fun q => (q l).elim,fun _ => l ▸ u,?_⟩
      refine (r.relax (Nat.zero_le d) (fun _ => le_rfl) (fun _ => le_rfl)).rename id ?_
        (fun _ _ _ => le_rfl) (fun _ _ _ _ _ h => h)
      exact fun _ _ a => ⟨a.1,fun w => a.2.2 _ h (Stamped.value w a.2.1)⟩
    refine ⟨_,fun _ => rfl,fun u => (l u).elim,?_⟩
    exact ((pay _).pull (forgetState s) (N := carryTo M s (d+v))
      (fun _ => le_max_left ..)).rename id (fun _ _ e => e.1) (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h => h)
  choose b z w k using q
  obtain ⟨K,v,e⟩ := (L.pull (forgetState s)).shrink i g inj b z w (fun t _ => (k t).shown.ctrl)
  exact ⟨K,v,fun t => (e t).symm ▸ k t⟩

end Pool
#print axioms Pool.split

end
end SCG.Hardy
