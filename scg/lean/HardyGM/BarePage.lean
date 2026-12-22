import HardyGM.BareStamp
import HardyGM.PageBorrow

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
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Set TreesOf Costs PaintCost
namespace BareRate
variable {S I Ω : Type} [Preorder Ω] [TopologicalSpace S]
  {hS : IsSurface S} {hc : ConnectedSpace S} {Φ : GM19.Frame S}
  {Γ Γ' : GM19.Painting S} {A : Motion Ω} {q₀ : Ω} {w : Lane} {m : ℕ}
  {Y U : Family P (Stamped Ω)} {value h₀ : Stamped Ω → ℕ}
  {D : Family P I} {time L z : I → ℕ} {F : Fare}

open Wallet
variable {G : ℕ → Fare} {fixed : Bool}
  {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}

def readFee (F : Fare) : Fare where
  margin := F.margin+6
  steps := 4+F.steps+2
  initial := F.initial
  gain := ⟨⟨fun n => F.gain n*20+14,fun _ _ h =>
    Nat.add_le_add_right (Nat.mul_le_mul_right 20 (F.gain.mono h)) 14,
    fun _ => Nat.succ_pos _⟩,(F.gain.tame.mul (Tame.const 20)).add (Tame.const 14)⟩

theorem read_uniform (h : Costs.Uniform G) :
    Costs.Uniform (fun p => readFee (G p)) := by
  refine ⟨h.margin.add (Tame.const 6),((Tame.const 4).add h.steps).add (Tame.const 2),h.initial,?_⟩
  obtain ⟨f,a,b⟩ := h.gain
  exact ⟨_,(a.mul (Tame.const 20)).add (Tame.const 14),fun _ _ _ x y =>
    Nat.add_le_add_right (Nat.mul_le_mul_right 20 (b _ _ _ x y)) 14⟩

theorem fund (r : Ready (readFee F) P M w c) (e : apex ≤ w.step i)
    (p : Posted w c Y (Stamped.rel (· ≤ ·)) M i value)
    (u : Metered U (Stamped.rel (· ≤ ·)) M 0 h₀ a) (z : a ≤ Ω₃)
    (x : ∀ s t, U.on s t → ¬q₀ ≤ t.2) : Funding Y U q₀ value h₀ M w c i a := by
  have g : j+(F.margin+6) ≤ w.top := r.room
  have k := r.start
  exact ⟨r.seen,by omega,by omega,e,p,u,z,x⟩

theorem read_gain (F : Fare) (z L : ℕ) (l : 0 < L) :
    F.gain z*(L+19)+7+7 ≤ (readFee F).gain z*L := by
  change _ ≤ (F.gain z*20+14)*L
  rw [Nat.add_mul,Nat.mul_assoc]
  exact (Nat.add_assoc _ 7 7).le.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
    (Nat.le_mul_of_pos_right _ l))

variable [WellQuasiOrderedLE Ω] {rot : Pivot (QuasiOrder.labelOrder Ω)}
  {B₀ : Set (ColouredPainting (thinScheme hS hc Φ q₀))}
  {X : I → ColouredPainting (thinScheme hS hc Φ q₀)}

theorem Funding.read (bill : Funding Y U q₀ value h₀ M w c i a) (page : FullPage fixed 2 G)
    (bound : n ≤ m) (cap : IsCappedSurface S Shat) (g : difficulty Shat ≤ m)
    (v : Φ.V.ncard ≤ m) (rd : Ready (readFee (G m)) P M w c)
    (p : Stamp fixed rot (wallet Y U q₀ hS hc Φ value h₀) (markers q₀) M (snapshot w c (i+4)))
    (u : fixed = true → Together B₀) (r : Paint.Protected B₀) (d : Pins.Scarce B₀ n (markers q₀))
    (t : OrderedSize time z) (l : ∀ x, 0 < L x)
    (q : ∀ s x, D.on s x → (G m).initial w.top ≤ z x ∧ X x ∈ B₀ ∧
      (focus (permit Y value (time x) (L x)) (permit U h₀ (time x) (L x)) hS hc Φ q₀).Allows s
        (X x) ∧ sizeAt (z x) (X x)) :
    Posted w c D (Records (fun x y => rot.flex (X x) (X y)) time)
      M (i+(readFee (G m)).steps) (fun x => (readFee (G m)).gain (z x)*L x) := by
  have : Nonempty Ω := ⟨q₀⟩
  have k : j+((G m).margin+6) ≤ w.top := rd.room
  refine Posted.grow (p.deduct (D := D) (H := X) (time := time) (z := z) (L := fun x => L x+19)
    (@page n m bound) cap g v u r d ⟨rd.seen,by omega,rd.start,rd.seed⟩ (by omega)
    ⟨?_,fun _ => Nat.succ_pos _,fun _ _ y => (q _ _ y).1,t⟩) ?_ (fun x => read_gain _ _ _ (l x))
  · intro s x e
    obtain ⟨_,m,b,p⟩ := q _ _ e
    exact ⟨m,bill.allows b,p⟩
  change i+4+(G m).steps+2 ≤ i+(4+(G m).steps+2)
  omega

end BareRate
#print axioms BareRate.Funding.read

end
end SCG.Hardy
