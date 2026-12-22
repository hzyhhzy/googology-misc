import HardyGM.PageGuest
import HardyGM.PageRule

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

theorem Stays.few (w : Stays rot D₀ v) (m : q' ∈ v) (a : Few N₀ q' x)
    (z : Bool) (t : Set S → Spin) (o : SurfaceOrientation S) :
    Few N₀ (flag z q') (make o (rot.rep t x)) := by
  refine a.transport id ?_
  rintro e ⟨i,k,r⟩
  refine ⟨e,⟨i,k,?_⟩,rfl⟩
  cases q' with
  | inl q =>
    have h : (tilde e).ncard = 2 ∧ χ.Ω2.le q ((rot.rep t x).φ e) := ⟨r.1,r.2.1⟩
    rw [φ,skip _ h.1,rot.one] at h
    exact h
  | inr q =>
    have h : (tilde e).ncard = 3 ∧ χ.Ω3.le q ((rot.rep t x).φ e) := ⟨r.1,r.2.1⟩
    rw [φ] at h
    have b : ¬rot.active (x.φ e) :=
      fun y => w.fixed _ m ((rot.compat _ _ h.2).1.mpr ((rot.stays _ _).mpr y))
    rw [rot.still _ _ b] at h
    exact h

theorem Wallet.oriented_allows {t L : ℕ} (p : rot.Polar o x)
    (h : (D₀.labels t L).Allows s x) :
    ((D₀.oriented rot).labels t (L+5)).Allows s (make o x) := by
  have q := Pivot.Guests.allowed p h
  refine ⟨?_,?_,?_⟩
  · intro e m i d
    have r := q.two e m i d
    exact ⟨⟨r.1.1,r.2⟩,Nat.add_le_add_right r.1.2 5⟩
  · intro e m i d
    have r := q.three e m i d
    exact ⟨⟨r.1.1,r.2⟩,Nat.add_le_add_right r.1.2 5⟩
  intro e m i d
  have r := q.long e m i d
  exact ⟨⟨r.1.1,r.2⟩,r.1.2.trans (Nat.le_add_right ..)⟩

def guestFee (F : Fare) : Fare where
  margin := F.margin
  steps := F.steps+1
  initial := F.initial
  gain := ⟨⟨fun t => F.gain t*6,fun _ _ h => Nat.mul_le_mul_right 6 (F.gain.mono h),
    fun _ => Nat.mul_pos (F.gain.pos _) (by decide)⟩,F.gain.tame.mul (Tame.const 6)⟩

theorem guest_uniform (h : Costs.Uniform F') :
    Costs.Uniform (fun x => guestFee (F' x)) := by
  refine ⟨h.margin,h.steps.add (Tame.const 1),h.initial,?_⟩
  obtain ⟨f,a,b⟩ := h.gain
  exact ⟨_,a.mul (Tame.const 6),fun _ _ _ x y => Nat.mul_le_mul_right 6 (b _ _ _ x y)⟩

theorem Stamp.orient [Nonempty α] (p : Stamp false rot D₀ v M u₀)
    (cap : IsCappedSurface S Shat) (o : SurfaceOrientation S) (l : 2 ≤ j)
    (g : difficulty Shat ≤ m) (v₀ : χ.Φ.V.ncard ≤ m)
    (r : Paint.Protected A₀) (b : Scarce A₀ N₀ v)
    (d : PageSpec true N₀ (2*v.length) m (fun _ _ => True) F) :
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
  have k₀ := d cap (l.trans f.le) len g v₀ trivial p' (fun _ => y) safe a (Base.same Q)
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
#print axioms PaintCost.Stamp.orient

end
end SCG.Hardy
