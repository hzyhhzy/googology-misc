import HardyGM.ChargeCuts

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

variable {ℓ : ℕ} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

structure Site (C : Roster P (ColouredPainting χ)) (W : Load) (triples : Bool) : Prop where
  cuffs : 0 < W.cuffs
  floor : 0 < W.floor
  data : ∀ s p, (ledger C).on s p → W.floor ≤ p.time ∧ sizeAt (W.size p.time) p.val ∧
    (C.part p.time (W.size p.time) p.price).on s p.val
  group : ∀ s p s' q, (ledger C).on s p → (ledger C).on s' q →
    Together {p.val,q.val} ∧ (triples = true → Companions q.val.Γ ∧ samePairs p.val q.val)

def since (C : Roster P A) (ℓ : ℕ) (bound : ℕ → ℕ) : Roster P A where
  all := C.all
  part t z L := (C.part t z L).subset (fun _ => ℓ < t ∧ bound t ≤ z)
  forget := fun h => C.forget h.1
  more := fun {_ _ _ _ _} a b {_ _} e => ⟨C.more a b e.1,e.2.1,e.2.2.trans a⟩

def visit (C : Roster P A) (W : Load) (T : StepRate) (u : Amplifier) (ℓ : ℕ) :=
  prepaid (since C ℓ (fun t => u (W.space T ℓ t))) (fun t => u (W.space T ℓ t))

omit [T2Space S] [T2Space Shat] in
theorem Site.accept (h : Site C W triples) (r : Charges F' Z A₁ τ)
    (l : ℓ < p.time) (a : (ledger C).on s p) :
    ((kept (visit C W τ A₁ ℓ)).part p.time (A₁ (W.space τ ℓ p.time))
      (A₁ (W.space τ ℓ p.time)*p.price)).on s p.val := by
  obtain ⟨_,u,g⟩ := h.data s p a
  have b := (W.space_size τ ℓ p.time).le.trans (r.step.id_le _)
  exact ⟨⟨_,p.pos,le_rfl,C.more b le_rfl g,l,le_rfl⟩,u.1.trans b,u.2.trans b⟩

omit [T2Space S] [T2Space Shat] in
theorem Site.protected (h : Site C W triples) (a : (ledger C).on s p)
    (f : Base P Q) (T : StepRate) (U : Amplifier) :
    Protected ((visit C W T U p.time).pull f) p.val triples := by
  rintro t z L k y ⟨l,v,_,g,w,_⟩
  exact h.group _ _ (f.atP k) ⟨y,t,l,p.clock.trans w,v⟩ a ⟨z,g⟩

omit [T2Space S] [T2Space Shat] in
theorem Charges.room (r : Charges F' Z A₁ τ) (W : Load) (a : m ≤ W.size ℓ) (b : n ≤ W.size ℓ) :
    withTriples m n ≤ W.space τ ℓ ℓ := by
  have d := W.space_min τ ℓ ℓ
  rw [max_self] at d
  exact (Nat.mul_le_mul_left 3 (tower.rise commonHeight (Nat.add_le_add a b))).trans
    ((r.height (W.size ℓ)).trans d)

omit [T2Space S] [T2Space Shat] in
theorem Charges.initial (r : Charges F' Z A₁ τ) (W : Load) :
    stageBound (W.size 0) 0 ≤ W.space τ 0 0 :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (r.room W le_rfl (Nat.zero_le _))

end PaintCost
#print axioms PaintCost.Site.accept
#print axioms PaintCost.Charges.room

end
end SCG.Hardy
