import HardyGM.PinRate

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

open GM19.TangleDatum
variable [T2Space S] [T2Space Shat] {F₀ : Set S} {Φ₀ : GM19.Frame ↥F₀ᶜ}
  {N₀ Z₀ V₀ : Set ↥F₀ᶜ} {ε : Set ↥F₀ᶜ → Bool}
  {tag₀ : ↥F₀ᶜ → Option ZData}
  {token : α ⊕ α} {D₁ : TangleDatum cap χ} {ξ : Rim.Arrows D₁ β}
  {R₀ : GM19.Slice F₀ D₁} {hX : IsSurface ↥F₀ᶜ} {hC : ConnectedSpace ↥F₀ᶜ}
  {hπ : π.IsWQO} {badge : α} {B₀ : ℕ}

open Pins Wallet
variable {v : List (α ⊕ α)} {fixed : Bool} {R : ℕ}
  {X₀ : I → Rim.Chart cap χ π F₀ B₀}

structure CapPin (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (D : Wallet P χ) (A : Set (ColouredPainting χ)) (fixed : Bool)
    (v : List (α ⊕ α)) (q : α ⊕ α) (R : ℕ) (M : P.Pt → ℕ)
    (u₀ : Credit) (n ν : ℕ) (F : Fare) : Prop where
  earlier : PageSpec fixed R v.length ν (fun _ _ => True) F
  frame : 2 ≤ j
  count : IsPaintingClass χ A
  guard : Paint.Protected A
  few : Scarce A R (q :: v)
  stamp : Stamp fixed rot D (q :: v) M u₀
  genus : difficulty Shat ≤ ν
  vertices : χ.Φ.V.ncard ≤ n

omit [T2Space S] [T2Space Shat] in
theorem CapPin.context (g : CapPin cap rot D₀ A₀ fixed v token R M u₀ n ν F)
    {Y : Family Q (Stamped β)} (f : Base P Q) (h : Ready (pinRow F n B₀) Q N w c)
    (act : Active u₀ w c i) (amount : ∀ s, M (f.atP s) ≤ N s) (p : π.IsWQO)
    (arm : Posted w c Y (Stamped.rel π.le) N i rate) :
    PinChart cap rot (D₀.pull f) A₀ fixed v token R N w c i Y rate π B₀ (min n ν) ν F := by
  have y : Ready F Q N w c := ⟨h.seen,h.room,h.start,(le_max_left ..).trans h.seed⟩
  have a : wheelCodes (2*B₀+3)+modesBound n B₀+2^(12*n+1)+1 ≤ c :=
    (le_max_right ..).trans h.seed
  exact ⟨g.earlier,y,g.frame.trans f.le,g.stamp.legal _ (List.mem_cons_self ..),g.count,
    g.guard,g.few,(g.stamp.pull f amount).active act,p,arm,le_trans (Nat.le_add_right ..)
    ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans a)),g.genus,min_le_right ..⟩

theorem CapPin.rows [Infinite α] (g : CapPin cap rot D₀ A₀ fixed v token R M u₀ n ν F)
    (hd : χ.IsDisjoint) (hF : IsFeature χ.Φ K) (v : K.V.ncard + K.E.ncard ≤ n)
    (r₀ : K.V.ncard ≤ ν) :
    Places rot (rowRoster cap hd (D₀.page A₀) token K B₀) M u₀ (pinRow F n B₀) := by
  intro k Q f β π p I X D N w c i Y rate time L z h act amount q
  by_cases u₁ : ∃ D : TangleDatum cap χ, Nonempty (Row D (Rim.label token) K B₀)
  case neg =>
    apply Posted.empty
    intro s x o
    obtain ⟨d,_,r,_⟩ := q.place s x o
    exact u₁ ⟨d,⟨r⟩⟩
  obtain ⟨d,⟨r⟩⟩ := u₁
  have hprop : K.IsProper := by
    rintro x ⟨hxb, hxU⟩
    exfalso
    exact disjoint_left.mp r.T_inter ((r.slice rfl).bd_sub_T hxb) hxU
  have : ConnectedSpace S := χ.connected
  have hR : K.R.Finite := GM07.finite_regions_of_isProper χ.isSurface hprop
  let R := sUnion '' 𝒫 K.R
  have : Finite ↥R := (hR.finite_subsets.image sUnion).to_subtype
  have s₀ : wheelCodes (2*B₀+3) + modesBound n B₀ + 2^(12*n+1)+1 ≤ c := (le_max_right ..).trans h.seed
  have s₁ : modesBound n B₀ ≤ c := (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans s₀))
  have s₂ : 2^(12*n+1) ≤ c := (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans s₀)
  have size : Nat.card ↥R ≤ c := (row_count χ.isSurface hF hR g.vertices v).trans s₂
  let V (x : ↥R) := (Subtype.val : ↥x.valᶜ → S) ⁻¹' K.V
  let U (x : ↥R) := pinUnion cap hd (D₀.pull f) A₀ (F.initial w.top) token Y rate π (V x) B₀ time z L X
  have price : ∀ x, Posted w c (U x) (Records (PaintCost.compare rot π X) time) N (i+2+F.steps+n+1)
      (fun x => F.gain (3*z x)*(L x+12)+8*n+5) := by
    intro x
    obtain ⟨fin,b⟩ := singleSheet x.valᶜ K.V K.finite_V
    rw [Nat.mul_one] at b
    have vb : (V x).ncard ≤ min n ν := b.trans (le_min ((Nat.le_add_right ..).trans v) r₀)
    have m₁ : 2 ^ min n ν ≤ 2^n := Nat.pow_le_pow_right Nat.zero_lt_two (min_le_left ..)
    have u : (optionsBound B₀)^min n ν ≤ (optionsBound B₀)^n :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (min_le_left ..)
    have p' : modesBound (min n ν) B₀ ≤ c :=
      (Nat.mul_le_mul m₁ (Nat.mul_le_mul m₁ (Nat.mul_le_mul m₁ u))).trans s₁
    refine Posted.grow ((g.context f h act amount p q.paid).price hd fin vb p' q.clock)
      (Nat.add_le_add_right (Nat.add_le_add_left (min_le_left ..) _) _) ?_
    exact fun _ => Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left ..)) _) _
  have t := Posted.cover (D := D) h.seen ((Nat.le_add_right ..).trans h.room) size price (by
    intro s x o
    obtain ⟨U₀,a₀,r',e⟩ := q.place s x o
    let l : ↥R := ⟨r'.T,_,sep_subset _ _,r'.T_eq.symm⟩
    refine ⟨l,?_⟩
    have p₀ := q.used s x o
    generalize eqX : X x = Y₀ at e p₀
    obtain ⟨Y₀,ξ⟩ := Y₀
    change Y₀ = _ at e
    subst Y₀
    let y : Rim.Chart cap χ π l.val B₀ := ⟨U₀,r'.slice rfl,ξ,r'.hb,
      fun A h => q.valid _ _ (p₀ A h).1⟩
    exact ⟨y,⟨⟨a₀,(le_max_left ..).trans (q.size s x o)⟩,r'.cov,p₀,Rim.limits r' rfl⟩,eqX.symm⟩)
  apply Posted.grow t
  · change i+2+F.steps+n+1+1 ≤ i+(2+F.steps+n+1+1)
    omega
  exact fun x => pin_gain (q.pos x)

theorem CapPin.ready [Infinite α] (g : CapPin cap rot D₀ A₀ fixed v token R M u₀ n ν F)
    (hd : χ.IsDisjoint)
    (hk : (i = 2 ∧ Rim.label token ∈ χ.Ω2.E) ∨ (i = 3 ∧ Rim.label token ∈ χ.Ω3.E))
    (hF : IsFeature χ.Φ K) (v : K.V.ncard + K.E.ncard ≤ n)
    (r₀ : K.V.ncard ≤ ν) :
    ReadyPlaces rot (rowRoster cap hd (D₀.page A₀) token K B₀) M u₀ (pinRow F n B₀) := by
  refine ⟨IsWellBehavedPlaces.mono
    (rowPlaces_wellBehaved hd g.count (static₂ χ cap) hk K B₀) ?_,
    g.rows hd hF v r₀⟩
  rintro x ⟨s,D,m,r,h⟩
  exact ⟨D,m,r,h⟩

end PaintCost
#print axioms PaintCost.CapPin.ready

end
end SCG.Hardy
