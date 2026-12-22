import HardyGM.Site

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

variable [Nonempty α] {b₀' : Charge}

def Front (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ) (γ : O)
    (W : Load) (T : StepRate) (u : Amplifier) (triples : Bool) :=
  ∀ {Q : Upper.Frame (j+1)} (f : Base P Q) (N : Q.Pt → ℕ),
    (∀ s, M (f.atP s) ≤ N s) → (∀ s, j+2 ≤ N s) → Cargo f M N γ →
    ∃ b : O, Λ ≤ b ∧ b+Λ ≤ γ ∧ Shown Q N b (headroom W T u 0) ∧
      let D := (visit C W T u 0).pull f
      let v := Credit.mk b (headroom W T u 0)
      Cuts rot D N v cap (stageBound (W.size 0) 0) ∧ NoTriple rot D N v triples

def Back (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (hd : χ.IsDisjoint) (M : P.Pt → ℕ)
    (γ : O) (W : Load) (T : StepRate) (u : Amplifier) (F : ℕ → Fare) (triples : Bool) :=
  ∀ s p, (ledger C).on s p → ¬early cap (W.size 0) triples p.val →
    ∃ d ≤ headroom W T u p.time*p.price,
    ∀ {Q : Upper.Frame (j+1)} (f : Base (future s) Q) (N : Q.Pt → ℕ),
      (∀ t, carryTo M s d (f.atP t) ≤ N t) → (∀ t, j+2 ≤ N t) → Cargo f (carryTo M s d) N γ →
      ∃ b : O, Λ ≤ b ∧ b+Λ ≤ γ ∧ Shown Q N b (headroom W T u p.time) ∧
        let D := (visit C W T u p.time).pull ((forgetState s).thenBase f)
        let v := Credit.mk b (headroom W T u p.time)
        let n := withTriples (W.size 0) p.val.Γ.E.ncard
        Supply D N v ∧ Cuts rot D N v cap n ∧
          Trials rot D hd N v (F (W.space T p.time p.time)) cap p.val n triples

theorem Site.front (r : Charges F' Z A₁ τ) (h : Site C W triples)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ W.size 0) (hb : b₀ ≤ W.size 0)
    (hc : c₀ ≤ W.size 0) (hv : χ.Φ.V.ncard ≤ W.size 0)
    (l : Front cap rot C M γ W τ A₁ triples) :
    Opening C rot.flex (early cap (W.size 0) triples) M γ W τ A₁ := by
  intro Q f N g w a
  obtain ⟨b,k,o,m,d,p⟩ := l f N g w a
  let D := (visit C W τ A₁ 0).pull f
  have s := (W.space_size τ 0 0).le
  refine ⟨(kept D).filter (early cap (W.size 0) triples),b,k,o,m,
    r.first e (ha.trans s) (hb.trans s) (hc.trans s) (hv.trans s) (r.initial W) d p,?_⟩
  exact fun _ x z => ⟨h.accept r x.clock z.1,z.2⟩

theorem Site.back (r : Charges F' Z A₁ τ) (h : Site C W triples)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ W.size 0) (hb : b₀ ≤ W.size 0)
    (hc : c₀ ≤ W.size 0) (hv : χ.Φ.V.ncard ≤ W.size 0)
    (l : Back cap rot C hd M γ W τ A₁ F' triples) :
    After C rot.flex (early cap (W.size 0) triples) M γ W τ A₁ := by
  intro s p g z
  obtain ⟨d,u,w⟩ := l s p g z
  refine ⟨d,u,?_⟩
  intro Q f N b q a
  obtain ⟨i,k,o,m,y,v,t⟩ := w f N b q a
  let f' := (forgetState s).thenBase f
  let D := (visit C W τ A₁ p.time).pull f'
  have l := (W.space_size τ p.time p.time).le
  have l' := W.grow (Nat.zero_le p.time)
  have te := (h.data _ _ g).2.1.2
  refine ⟨kept (reduced D rot cap (W.size 0) triples p.val),i,k,o,m,
    r.rest e ha hb hc (l'.trans l) ((hv.trans l').trans l) (te.trans l)
      (r.room W l' te) z (h.protected g f' τ A₁) y v t,?_⟩
  intro j x e
  have b := h.accept r (Records.later e) e.1.1
  exact ⟨⟨b.1,e.1.2,fun v => e.2 (.inl v)⟩,b.2⟩

theorem Site.bill (r : Charges F' Z A₁ τ) (h : Site C W triples)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ W.size 0) (hb : b₀ ≤ W.size 0)
    (hc : c₀ ≤ W.size 0) (hv : χ.Φ.V.ncard ≤ W.size 0)
    (s : a < κo (j+6)) (v : Shown P M b₀'.start n) (m : Shown P M a n)
    (t : n+j ≤ W.size 0)
    (lo : Front cap rot C M (ticket b₀' j a) W τ A₁ triples)
    (hi : Back cap rot C hd M (ticket b₀' j a) W τ A₁ F' triples) :
    Invoice C rot.flex M (ticket b₀' j (a+1)) (W.opening τ) (W.factor τ) :=
  invoice_step r.step h.cuffs h.floor (fun _ _ x => (h.data _ _ x).1) s v m t
    (early cap (W.size 0) triples) (h.front r e ha hb hc hv lo) (h.back r e ha hb hc hv hi)

end PaintCost
#print axioms PaintCost.Site.bill

end
end SCG.Hardy
