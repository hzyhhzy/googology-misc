import HardyGM.Strip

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
variable {m : ℕ}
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

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

theorem Transit.linear (h : Transit (upright χ.Ω3) D₀ A₀ M W τ γ) (rot : Pivot χ.Ω3) :
    Transit rot D₀ A₀ M W τ γ := by
  obtain ⟨k,v,l⟩ := h
  refine ⟨k,invoice_map v Eq (fun _ _ _ _ _ h => ⟨_,h,rfl⟩) ?_,l⟩
  rintro x y _ _ rfl rfl z
  exact rot.of_linear (upright_linear z)

theorem Prior.noTriple [T2Space S] [Nonempty α] (p : Prior j τ (phase cap χ L₀ a triples))
    (w : ProjectionLaw u τ) (v : Scene cap χ W j d triples)
    (h : Balances D₀ M d a L₀) (m : Method rot D₀ A₀ M d triples)
    (cl : IsPaintingClass χ A₀) (g : Cargo f₀ M N (phase cap χ L₀ a triples)) :
    NoTriple rot (callAt D₀ A₀ W τ u 0 f₀) N u₀ triples := by
  intro e
  subst triples
  obtain ⟨W',v',b'⟩ := v.strip w
  have a' : Transit (upright χ.Ω3) D₀.strip A₀ M W' τ (phase cap χ L₀ a true) :=
    p.simple strip_due v' (Wallet.strip_meter h (m.turns rfl))
      ⟨Or.inl ⟨rfl,by simp⟩,by simp,by simp⟩ (Or.inl cl.similarly_oriented)
  refine fun {_ _} f => Check.sub (C' := (kept (callAt D₀ A₀ W τ u 0 f₀)).filter
    (fun y => ¬(trios y).Nonempty)) ((a'.linear rot).check b' w g) ?_ f
  rintro t z L s x ⟨⟨⟨i,v',k,⟨a,b,c,vx,zx⟩,_⟩,z'⟩,n⟩
  refine ⟨⟨i,v',k,a,Wallet.strip_allows b n,?_,?_,zx⟩,z'⟩
  · simpa only [b'.floor,ite_true] using c
  have r : W.size t ≤ W'.size t := by
    rw [b'.size,max_eq_left (Nat.zero_le _)]
    exact (τ.up _).le
  exact ⟨vx.1.trans r,vx.2.trans r⟩

theorem Prior.opening [T2Space S] [Nonempty α] (p : Prior j τ (phase cap χ L₀ a triples))
    (w : ProjectionLaw u τ) (v : Scene cap χ W j d triples)
    (h : Balances D₀ M d a L₀) (m : Method rot D₀ A₀ M d triples)
    (cl : IsPaintingClass χ A₀) :
    OpeningAt cap rot D₀ A₀ W τ u M (phase cap χ L₀ a triples) triples := by
  intro Q f N _ _ g
  exact ⟨p.forward w v h m cl g (Or.inl rfl),fun _ => p.noTriple w v h m cl g⟩

end PaintCost
#print axioms PaintCost.Prior.opening

end
end SCG.Hardy
