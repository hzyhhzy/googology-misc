import HardyGM.SurfaceClock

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

theorem Stamp.invoice [Nonempty α] (p : Stamp fixed rot D₀ [] M (snapshot w c i))
    (h : ∀ j γ, Prior j τ γ)
    (u : 3 ≤ k) (l : k+4 ≤ w.top) (s : Scene cap χ W k 4 true)
    (f : Base P Q) (m : ∀ t, M (f.atP t) ≤ N t) (cargo : Cargo f M N (w.step (i+1)))
    (b : fixed = true → Together A₀) (q : Paint.Protected A₀) :
    Invoice ((D₀.incur f (w.setup c i)).rosterFor A₀ W) rot.flex N
      (w.step (i+1)) (W.opening τ) (W.factor τ) := by
  obtain ⟨r,d⟩ := p.toSponsor.balances (d := 4) cargo (w.monotone (Nat.le_succ i))
  obtain ⟨g,e⟩ := p.charge u f m (w.setup c i) b q
  have a : (firstPart cap (κo k) true).start ≤ w.step i := by
    change (Upper.internal Ω₃).start ≤ w.step i
    rw [internal_top]
    exact p.high
  exact (h k _ le_rfl s d g e).enlarge (w.ticket_le a l (level cap χ r + 1)) le_rfl

theorem page_borrow {d f n z p h : ℕ} (g : d+f ≤ h) (r : n ≤ z) (l : 0 < p) :
    d+f*(n+p) ≤ h*(z+2)*p := by
  calc d+f*(n+p) ≤ (d+f)*(n+p) := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
       _ ≤ h*((z+2)*p) := by
          refine Nat.mul_le_mul g ?_
          rw [Nat.add_mul]
          have := Nat.le_mul_of_pos_right z l
          omega
       _ = _ := (Nat.mul_assoc ..).symm

theorem Stamp.first_page [Nonempty α] (p : Stamp fixed rot D₀ [] M (snapshot w c i))
    (h : ∀ j γ, Prior j τ γ)
    (u : 2 ≤ j) (l : j+5 ≤ w.top) (s : Scene cap χ W (j+1) 4 true)
    (b : fixed = true → Together A₀) (q : Paint.Protected A₀)
    (v : Shown P M w.start c)
    (e : ∀ s x, D.on s x → w.setup c (i+2) ≤ time x ∧ W.floor ≤ time x ∧
      time x ≤ z x ∧ W.opening τ + W.factor τ (time x) ≤ growthFee τ (z x) ∧
      H x ∈ A₀ ∧ (D₀.labels (time x) (L x)).Allows s (H x) ∧
      sizeAt (W.size (time x)) (H x)) (a : ∀ x, 0 < L x) :
    Posted w c D (Records (fun x y => rot.flex (H x) (H y)) time) M (i+3)
      (fun x => growthFee τ (z x)*(z x+2)*L x+7+7) := by
  refine Posted.unload v (by omega) ?_
  intro Q f N y level' cargo
  have c' : Cargo f M N (w.step (i+1)) :=
    fun z => Cargo.use f cargo z (w.monotone (Nat.le_succ _))
  have inv := p.invoice h (by omega) (by omega) s f y c' b q
  refine Posted.borrow (v.pull f y) (by omega) inv le_rfl
    (fun x y => H x = y.val ∧ time x = y.time) ?_ ?_
  · intro s' x o
    obtain ⟨n,k,t,g,m,u',a'⟩ := e _ _ o
    have l' : w.setup c i ≤ time x :=
      (Nat.pow_le_pow_left (Nat.add_le_add_left (show i ≤ i+2 by omega) _) _).trans n
    refine ⟨⟨H x,time x,w.setup c i+L x,s.positive.trans_le k,
      (by have := a x;omega)⟩,⟨_,m,Wallet.incur_allows u' _,k,a',a'⟩,
      ⟨rfl,rfl⟩,page_borrow g (l'.trans t) (a x)⟩
  rintro x y s t ⟨m,n⟩ ⟨k,l⟩ (q|q)
  · exact Or.inl (by change rot.flex (H x) (H y);rw [m,k];exact q)
  exact Or.inr (by rw [n,l];exact q)

end PaintCost
#print axioms PaintCost.Stamp.first_page
end
end SCG.Hardy
