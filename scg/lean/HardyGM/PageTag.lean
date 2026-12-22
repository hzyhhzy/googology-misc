import HardyGM.PageMove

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

variable {v : List (α ⊕ α)} {v' : List (β ⊕ β)} {q' : α ⊕ α}
  {v₀ : Credit} {fixed : Bool} {rot' : Pivot χ'.Ω3}

open Pins
variable {N₀ : ℕ} {G₀ : ℕ → ℕ → Prop}

variable {D' : Wallet P χ'} {mv : α ⊕ α → β ⊕ β}

open Wallet Separate
variable {B' : Type} [Nonempty α] [T2Space S]

theorem convey_priced [Nonempty A] {D : Family P (Stamped A)}
    {R : A → A → Prop} {r : B' → B' → Prop} {f : Stamped A → ℕ} {i : A → B'}
    (u : Priced D (Stamped.rel R) γ M d f)
    (h : Function.Injective i) (b : ∀ x y, R x y → r (i x) (i y)) :
    Priced (convey D i) (Stamped.rel r) γ M d (via f i) := by
  refine u.rename (fun z => (z.1,Function.invFun i z.2)) ?_ (fun _ _ _ => le_rfl) ?_
  · rintro s ⟨t,x⟩ ⟨y,p,e⟩
    change i y = x at e
    subst x
    simp only [Function.leftInverse_invFun h y]
    exact p
  rintro s ⟨t,x⟩ ⟨t',y⟩ ⟨w,g,e⟩ ⟨w',g',e'⟩ q
  change i w = x at e
  change i w' = y at e'
  subst x y
  refine Stamped.intro fun k => b w w' ?_
  have l := Stamped.value q k
  simpa only [Function.leftInverse_invFun h w,Function.leftInverse_invFun h w'] using l


theorem Stamp.tag (p : Stamp fixed rot D₀ v M u₀) (c : Set S → ℕ) :
    ∃ ρ : Pivot (scheme χ c).Ω3, Stamp fixed ρ (D₀.separate c) (v.map Separate.move) M u₀ ∧
      ∀ x y, ρ.flex ((mark χ c).map x) ((mark χ c).map y) → rot.flex x y := by
  have e : Translate D₀ (D₀.separate c) Separate.move := by
    intro s t L b
    rw [Wallet.labels_separate]
    exact ⟨fun ⟨x,k,_,e⟩ => ⟨x,k,e⟩,fun ⟨x,k,e⟩ => ⟨x,k,trivial,e⟩⟩
  let r := Pins.tagging χ c
  have sp : Sponsor (D₀.separate c) M u₀ := by
    refine ⟨p.high,e.priced r p.toSponsor,fun i => convey_priced (p.rim i) (put_inj _) ?_⟩
    exact fun _ _ a => ⟨_,_,rfl,rfl,a⟩
  have q := e.basis r p.base
  cases fixed
  · exact ⟨Pivot.tag (χ := χ) rot c,⟨sp,r.legal p.legal,q,
      e.stays r (Pivot.tag_ext (χ := χ) rot c) p.move⟩,
      fun _ _ v => Pivot.from_map (Pivot.tag_ext (χ := χ) rot c) v⟩
  have k : rot = upright χ.Ω3 ∧ IsOrientableSurface S := p.move
  exact ⟨upright _,⟨sp,r.legal p.legal,q,⟨rfl,k.2⟩⟩,
    fun _ _ v => rot.of_linear (Separate.back _ (upright_linear v))⟩

theorem Stamp.names (p : Stamp fixed rot D₀ v M u₀) (g : Together A₀)
    (safe : Paint.Protected A₀) (few : Scarce A₀ N₀ v)
    (step : ∀ {β : Type} [Infinite β] {χ' : ColourScheme S β}
      {ρ : Pivot χ'.Ω3} {G : Wallet P χ'} {A : Set (ColouredPainting χ')}
      {v' : List (β ⊕ β)}, χ'.Φ.V.ncard = χ.Φ.V.ncard → v'.length = v.length →
      Stamp fixed ρ G v' M u₀ → χ'.IsDisjoint → IsPaintingClass χ' A →
      Paint.Protected A → Scarce A N₀ v' → Check (G.page A) ρ.flex M u₀ F) :
    Check (D₀.page A₀) rot.flex M u₀ F := by
  obtain ⟨c,i⟩ := Set.countable_iff_exists_injOn.mp χ.Φ.finite_sides.countable
  obtain ⟨ρ,h,a⟩ := p.tag c
  have w : Paint.Protected ((mark χ c).map '' A₀) := by
    rintro _ ⟨x,m,rfl⟩
    exact safe _ m
  let A' := classOf ((mark χ c).map '' A₀)
  have q : Check ((D₀.separate c).page A') ρ.flex M u₀ F :=
    step (χ' := scheme χ c) (v' := v.map Separate.move) rfl (List.length_map ..) h (apart χ i) (g.map (mark χ c)).closed
      w.close (few.tag c).close
  intro k Q f
  refine Check.represent (C := D₀.page A₀) (V := (D₀.separate c).page A') (R := rot.flex)
    (S := ρ.flex) q (fun x y => (mark χ c).map x = y) ?_ ?_ f
  · rintro t z L s x ⟨u,l,b⟩
    refine ⟨_,⟨in_class (mem_image_of_mem (mark χ c).map u),?_,b⟩,rfl⟩
    rw [Wallet.labels_separate]
    exact Separate.allowed c l
  rintro x y _ _ rfl rfl l
  exact a x y l

end PaintCost
#print axioms PaintCost.Stamp.names
end
end SCG.Hardy
