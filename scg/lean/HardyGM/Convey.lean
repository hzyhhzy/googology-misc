import HardyGM.Turns
import HardyGM.CapSum
import GM.Separate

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
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)}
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

namespace Wallet

variable {B' : Type} [Nonempty α] {code : Set S → ℕ}

def convey (D : Family P (Stamped A)) (i : A → B') : Family P (Stamped B') where
  on s z := ∃ x, D.on s (z.1,x) ∧ i x = z.2
  grow := by rintro _ _ _ h ⟨x,d,e⟩;exact ⟨x,D.grow h d,e⟩

def via [Nonempty A] (f : Stamped A → ℕ) (i : A → B') (z : Stamped B') :=
  f (z.1,Function.invFun i z.2)

theorem permit_convey [Nonempty A] (D : Family P (Stamped A))
    (f : Stamped A → ℕ) {i : A → B'} (h : Function.Injective i) (t L : ℕ) :
    permit (convey D i) (via f i) t L = (permit D f t L).send i (fun _ => True) := by
  unfold permit convey Family.send
  congr 1
  funext s b
  apply propext
  change ((∃ x, D.on s (t,x) ∧ i x = b) ∧ f (t,Function.invFun i b) ≤ L) ↔
    ∃ x, (D.on s (t,x) ∧ f (t,x) ≤ L) ∧ True ∧ i x = b
  constructor
  · rintro ⟨⟨x,d,rfl⟩,p⟩
    exact ⟨x,⟨d,by rwa [Function.leftInverse_invFun h x] at p⟩,trivial,rfl⟩
  rintro ⟨x,⟨d,p⟩,_,rfl⟩
  exact ⟨⟨_,d,rfl⟩,by rwa [Function.leftInverse_invFun h x]⟩

theorem convey_cost [Nonempty A] {D : Family P (Stamped A)}
    {R : A → A → Prop} {r : B' → B' → Prop} {f : Stamped A → ℕ} {i : A → B'}
    (u : Metered D (Stamped.rel R) M d f a)
    (h : Function.Injective i) (b : ∀ x y, R x y → r (i x) (i y)) :
    Metered (convey D i) (Stamped.rel r) M d (via f i) a := by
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

open Separate

def separate (D : Wallet P χ) (c : Set S → ℕ) : Wallet P (scheme χ c) where
  main := convey D.main move
  rim z := convey (D.rim z) (put (2+c z.val))
  value := via D.value move
  rate z := via (D.rate z) (put (2+c z.val))

theorem labels_separate (D : Wallet P χ) (c : Set S → ℕ) (t L : ℕ) :
    (D.separate c).labels t L = adjust c (D.labels t L) := by
  unfold separate labels adjust
  congr 1
  · exact permit_convey D.main D.value move_inj _ _
  funext i
  exact permit_convey (D.rim i) (D.rate i) (put_inj _) _ _

theorem mark_balance (v : Balances D₀ M d a L₀) (c : Set S → ℕ) :
    Balances (D₀.separate c) M d a L₀ := by
  refine ⟨convey_cost v.main move_inj ?_,fun i => convey_cost (v.rim i) (put_inj _) ?_⟩
  · rintro _ _ (h|h)
    · exact either.left ⟨_,_,rfl,rfl,h⟩
    exact either.right ⟨_,_,rfl,rfl,h⟩
  exact fun _ _ e => ⟨_,_,rfl,rfl,e⟩


theorem binary_convey (D : Wallet P χ) (c : Set S → ℕ) :
    (D.separate c).binary = convey D.binary (put 0) := by
  unfold separate binary convey
  congr 1
  funext s y
  apply propext
  constructor
  · rintro ⟨x|x,h,e⟩
    · exact ⟨x,h,Sum.inl.inj e⟩
    cases e
  rintro ⟨x,h,e⟩
  exact ⟨.inl x,h,congrArg Sum.inl e⟩

theorem ternary_convey (D : Wallet P χ) (c : Set S → ℕ) :
    (D.separate c).ternary = convey D.ternary (put 1) := by
  unfold separate ternary convey
  congr 1
  funext s y
  apply propext
  constructor
  · rintro ⟨x|x,h,e⟩
    · cases e
    exact ⟨x,h,Sum.inr.inj e⟩
  rintro ⟨x,h,e⟩
  exact ⟨.inr x,h,congrArg Sum.inr e⟩

theorem Turns.separate (h : D₀.Turns M d) (c : Set S → ℕ) :
    (D₀.separate c).Turns M d := by
  constructor
  · rw [binary_convey]
    rintro s t z y ⟨x,p,e⟩ ⟨x',p',e'⟩
    exact ⟨x,x',e.symm,e'.symm,h.same s t (z.1,x) (y.1,x') p p'⟩
  rw [ternary_convey]
  refine (convey_cost h.three (put_inj 1) (r := (scheme χ c).Ω3.le)
    (fun x y z => ⟨x,y,rfl,rfl,z⟩)).rename id (fun _ _ h => h) ?_ (fun _ _ _ _ _ e => e)
  rintro s ⟨t,z⟩ ⟨x,p,e⟩
  change put 1 x = z at e
  subst z
  change D₀.value (t,.inr (Function.invFun (put 1) (put 1 x))) ≤
    D₀.value (t,Function.invFun move (move (.inr x)))
  rw [Function.leftInverse_invFun move_inj _,Function.leftInverse_invFun (put_inj 1) _]

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.mark_balance
#print axioms PaintCost.Wallet.Turns.separate

end
end SCG.Hardy
