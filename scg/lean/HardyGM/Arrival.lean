import HardyGM.Route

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
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

variable {b₁ : Charge}

variable {U₁ : ℕ → Fare} {p₀ : O} {v₀ : Credit}

variable [Nonempty α]

omit [T2Space Shat] [Nonempty α] in
theorem initial_paid (r : StepLaw u τ) (v : Scene cap χ W j d triples)
    (h : Balances D₀ M d a L₀) (cl : IsPaintingClass χ A₀)
    (o : OpeningAt cap rot D₀ A₀ W τ u M (phase cap χ L₀ a triples) triples) :
    Front cap rot (D₀.rosterFor A₀ W) M (phase cap χ L₀ a triples) W τ u triples := by
  intro Q f N m e y
  obtain ⟨l,i⟩ := o f N m e y
  have z : Shown P M 0 (2*difficulty Shat+3) := ⟨fun _ => Hull.zero,fun _ => .zero _⟩
  have g := h.main.small.trans (below_limit _)
  refine ⟨(reserveAt W u τ 0 j 0).rank,le_self_add.trans (funded_le 0 _),
    reserve_gap g (ref_positive ..),(reserve_ready r v 0 z (Ω_pos _)).pull f m,?_,i _⟩
  have w := radius_cap (a₀ := W.size 0) (b₀ := 0) le_rfl (Nat.zero_le _)
  exact l.cuts cl ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans w)

theorem rest_paid (r : Charges Z U₁ u τ) (z : CostsOfFive F' Z)
    (v : Scene cap χ W j d triples) (h : Balances D₀ M d a L₀) (cl : IsPaintingClass χ A₀)
    (tr : triples = true → D₀.Turns M d) (hd : χ.IsDisjoint)
    (o : Passing cap rot D₀ A₀ W τ u M d (phase cap χ L₀ a triples))
    (k : Recover cap rot D₀ A₀ hd W τ u M d (phase cap χ L₀ a triples) a triples F') :
    Back cap rot (D₀.rosterFor A₀ W) hd M (phase cap χ L₀ a triples) W τ u Z triples := by
  intro s p g t
  obtain ⟨_,q,_,_,w⟩ := Wallet.allowed g
  obtain ⟨b,l,seen,paid⟩ := h.discounts tr q (difficulty Shat)
  have fa := h.main.small.trans (below_limit _)
  have fb := l.trans (ref_finite _ _ fa)
  refine ⟨d+p.price,carry_le r.step v p.time p.pos,?_⟩
  intro Q f N m e y
  obtain ⟨i,k'⟩ := o s p g f N m e y
  let X := D₀.pull (forgetState s)
  let Y := carryTo M s (d+p.price)
  have va : Funding X Y d := h.funds.pull (forgetState s) (fun _ => le_max_left ..)
  have l' := W.grow (Nat.zero_le p.time)
  have w' := radius_cap l' w
  refine ⟨(reserveAt W u τ p.time j b).rank,le_self_add.trans (funded_le p.time _),
    reserve_gap fa l,(reserve_ready r.step v p.time seen fb).pull f m,
    payment X Y va hd r.step v f m,i.cuts cl w',?_⟩
  obtain ⟨a₀,b₀,c₀,ha,hb,hc,⟨e'⟩⟩ := v.model
  have q' := radius_ge (W.size p.time)
  have l'' := l'.trans q'
  exact z.trials e' (ha.trans l'') (hb.trans l'') (hc.trans l'')
    (v.vertices.trans l'') (w.trans q') w' (i.exits k' cl)
    (k s p g t f N m e y b l (seen.pull f m) (paid.pull f m)) (radius_le r p.time)

end PaintCost
#print axioms PaintCost.initial_paid
#print axioms PaintCost.rest_paid

end
end SCG.Hardy
