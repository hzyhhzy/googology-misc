import HardyGM.Station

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
open TreesOf
namespace Rotated
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable {rot : Motion Ω}

open Costs
variable {F : Fare} {orig : Origin P Ω} {cond : Prop} {C : Roster P (PartialPatchwork Ω α β)}
  {Y : Family P (Stamped Ω)} {cost : Stamped Ω → ℕ} {z : I → ℕ}


def blank : Fare := ⟨0,0,Amplifier.const 1,Amplifier.const 1⟩
def single (F : Fare) : Fare := joined F blank

namespace Station
variable {W X : Family P (Sigma ι)} {f payoff ζ : Sigma ι → ℕ}

theorem single_step (cr : rot.Compatible (· ≤ ·)) (hz : cond → WellQuasiOrderedLE Ω)
    (nodes : cond → WellQuasiOrdered (Grove.sim (Grove.piece H T τ)))
    (o : Price orig rot C cond F)
    (h : Ready (single F) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c (Grove.piece H T τ) X M i Y cost
      ((single F).initial w.top) (fun x => time x.1) payoff ζ)
    (src : Carried orig (OrderIso.refl Ω).toOrderEmbedding (Grove.piece H T τ) X M
      (fun x => time x.1) payoff ζ)
    (b : Posted w c W (earlier rot time H T τ) M i f)
    (has : ∀ s x, X.on s x → Has (C.part (time x.1) (ζ x) (payoff x)) s H T τ x)
    (ch : ∀ s x, X.on s x → ∀ y, Grove.Child T x y → W.on s y ∧ f y ≤ payoff x) :
    Posted w c X (earlier rot time H T τ) M (i+(single F).steps)
      (priceBy (single F) ζ payoff) := by
  let U : Family P (Station H T τ) := active X C (fun x => time x.1) ζ payoff
  let p := fun a : Station H T τ => a.key
  let E := fun a : Station H T τ => a.expanded
  have r : ∀ x, (E x).whole = Grove.piece H T τ (p x) := fun _ => rfl
  have y := Costs.picked (p := p) a (Y := U) (fun _ _ u => u.1) r
  let go := fun a : Tip E => a.1.target a.2
  have stage : Posted w c (buds U E)
      (Records (rot.sim (Costs.value E)) (Costs.inherited E (time ∘ Sigma.fst ∘ p)))
      M (i+blank.steps) (Costs.inherited E (priceBy blank (ζ ∘ p) (payoff ∘ p))) := by
    have child' (a : Tip E) : Grove.Child T (p a.1) (go a) := a.1.child a.2
    refine b.rename go (fun s a d => (ch s _ d.1 _ (child' a)).1) ?_ ?_
    · intro s a d
      change f (go a) ≤ 1 * payoff (p a.1)
      rw [one_mul]
      exact (ch s _ d.1 _ (child' a)).2
    intro s a b d e r
    rcases r with r|r
    · exact .inl (a.1.spun b.1 _ _ r)
    change time (go b).1 ≤ time (go a).1 at r
    rw [child_index (child' b),child_index (child' a)] at r
    exact .inr r
  have t := Costs.join (E := E) (G := blank) o cr (Motion.Extends.id rot) hz h act y
    (src.pick (Y := U) (p := p) (fun _ _ u => u.1) r) stage
    (fun _ _ h => h.2) (by
      intro u g
      obtain ⟨i,j,l,v⟩ := nodes u (go ∘ g)
      exact ⟨i,j,l,(g i).1.forward (g j).1 _ _ v⟩)
  refine Costs.projects (p := p) (U := rot) (time := fun x => time x.1) (L := priceBy (single F) ζ payoff)
    (Y := U) r ?_ t
  intro s x u
  obtain ⟨A,k,d⟩ := has _ _ u
  exact ⟨A,⟨k.symm ▸ u,by rw [k];exact d⟩,k⟩

end Station
end Rotated
#print axioms Rotated.Station.single_step
end
end SCG.Hardy
