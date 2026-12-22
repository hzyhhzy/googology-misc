import HardyGM.ArcSparse
import HardyGM.PageOrient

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

open Pivot.Guests
variable {o : SurfaceOrientation S}

open Pivot

def Rect (μ g k : ℕ) := g ≤ μ ∧ k ≤ μ

def span (μ : ℕ) := weight μ μ

def reach (μ : ℕ) := max (span μ) (rowSize (2*4*5^(2*μ)) μ (span μ))

theorem weight_covers (g c : ℕ) : Rect (weight g c) g c := by
  have p : 0 < (4:ℕ)^g := pow_pos (by decide) _
  have r := (Nat.lt_two_pow_self (n := g)).le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) g)
  exact ⟨r.trans (Nat.le_mul_of_pos_left _ (by omega)),
    (Nat.le_add_right c 3).trans (Nat.le_mul_of_pos_right _ p)⟩

theorem span_le (μ : ℕ) : μ ≤ span μ := (weight_covers _ _).1
theorem reach_le (μ : ℕ) : span μ ≤ reach μ := le_max_left ..

theorem weight_rect {g c μ : ℕ} (h : weight g c ≤ span μ) :
    Rect (span μ) g c :=
  ⟨(weight_covers _ _).1.trans h,(weight_covers _ _).2.trans h⟩

theorem reach_row {c μ : ℕ} (h : N₀ ≤ μ) (l : c ≤ span μ) :
    rowSize (2*4*5^(2*N₀)) N₀ c ≤ reach μ := by
  have z := Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.mul_le_mul_left 2 h)
  exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (2*4) z)) 5))
    (Nat.add_le_add h l))) (le_max_right ..)

theorem Stamp.reorient [Nonempty α] (p : Stamp false rot D₀ v M u₀)
    (cap : IsCappedSurface S Shat) (o : SurfaceOrientation S) (l : 2 ≤ j)
    (g : difficulty Shat ≤ m) (v₀ : χ.Φ.V.ncard ≤ m)
    (r : Paint.Protected A₀) (b : Scarce A₀ N₀ v)
    (l₀ : G₀ (difficulty Shat) (numCuffs S))
    (d : PageSpec true N₀ (2*v.length) m G₀ F) :
    Check (D₀.page A₀) rot.flex M u₀ (guestFee F) := by
  have h : Stays rot D₀ v := p.move
  let B := {y | ∃ x ∈ A₀, ∃ t, y = make o (rot.rep t x)}
  have y : Together B := by
    refine Or.inr ⟨o,?_⟩
    rintro _ ⟨x,_,t,rfl⟩
    exact Pivot.Guests.pos _ _
  have safe : Paint.Protected B := by
    rintro _ ⟨x,a,t,rfl⟩
    exact r x a
  have a : Scarce B N₀ (Pivot.Guests.double v) := by
    rintro _ ⟨x,m,t,rfl⟩ _ i
    obtain ⟨q,k,z,rfl⟩ := record i
    exact h.few k (b _ m _ k) z t o
  intro k Q f I X D N w c i time L z rd act amount draw
  have p' := ((p.pull f amount).active act).oriented rd.seen
    ((Nat.le_add_right ..).trans rd.room) o
  let C := ((D₀.pull f).oriented rot).page B
  let E : Family Q (I × ColouredPainting χ.orient) := {
    on s p := D.on s p.1 ∧ (C.part (time p.1) (z p.1) (L p.1+5)).on s p.2 ∧
      ∃ t, p.2 = make o (rot.rep t (X p.1))
    grow e u := ⟨D.grow e u.1,(C.part _ _ _).grow e u.2.1,u.2.2⟩ }
  have u : Draw E Prod.snd (C.pull (Base.same Q)) (F.initial w.top) (time ∘ Prod.fst)
      (fun p => L p.1+5) (z ∘ Prod.fst) :=
    ⟨fun _ _ a => a.2.1,fun _ => Nat.succ_pos _,fun _ _ a => draw.size _ _ a.1,draw.clock.pre Prod.fst⟩
  have len : (Pivot.Guests.double v).length = 2*v.length := by simp [Pivot.Guests.double,two_mul]
  have k₀ := d cap (l.trans f.le) len g v₀ l₀ p' (fun _ => y) safe a (Base.same Q)
    Prod.snd E ⟨rd.seen,rd.room,rd.start,rd.seed⟩ (Active.now ..) (fun _ => le_rfl) u
  have step : i+1+F.steps = i+(guestFee F).steps := by change _ = i+(F.steps+1);omega
  rw [step] at k₀
  refine k₀.represent (fun x v => v.1 = x ∧ ∃ t, v.2 = make o (rot.rep t (X x))) ?_ ?_
  · intro s x m
    obtain ⟨q,w,b⟩ := draw.on s x m
    obtain ⟨t,f',e⟩ := polarize o (h.room (time x) (L x)) w
    refine ⟨(x,_),⟨m,⟨⟨X x,q,t,rfl⟩,Wallet.oriented_allows e f',b⟩,t,rfl⟩,⟨rfl,t,rfl⟩,?_⟩
    change F.gain (z x)*(L x+5) ≤ F.gain (z x)*6*L x
    rw [Nat.mul_assoc]
    have := draw.pos x
    exact Nat.mul_le_mul_left _ (by omega)
  rintro _ _ ⟨x,u⟩ ⟨y,v⟩ ⟨rfl,t,a'⟩ ⟨rfl,k,b'⟩ e
  change u = make o (rot.rep t (X x)) at a'
  change v = make o (rot.rep k (X y)) at b'
  subst u v
  refine e.imp ?_ id
  intro l
  obtain ⟨w,g,a⟩ := upright_linear l
  exact Pivot.both (t := t) (u := k) ⟨w,g,a.of_orient (hB := fun _ h => h.1) (hB' := fun _ h => h.1)⟩


end PaintCost
#print axioms PaintCost.Stamp.reorient

end
end SCG.Hardy
