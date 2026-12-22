import HardyGM.PlaneVolume
import HardyGM.PlaneMember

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
open LargeCore Cubic Restored Wallet SCG.Graph
namespace Plane
variable {p : ℕ} {Y : Family P (CutNode p)} {L : Envelope}
  {F : Fare} {x y : LargeCore p} {m : Mosaic x.graph} {σ : Option x.index → Spin}
  {k₀ : Bool × Spin} {w : Lane} {G : ℕ → Fare} {o : SurfaceOrientation Globe}

open BareRate
variable {Shat : Type} [TopologicalSpace Shat]

structure Portrait (p : ℕ) (k : Bool × Spin) where
  core : LargeCore p
  draw : Mosaic core.graph
  pins : Option core.index → Spin
  head : pins none = k.2
  order : ∀ v, draw.aligned (Mosaic.orient k.1) v (pins v)
  links : ∀ v, v ≠ none → paths core.graph v none (pins v)

def Portrait.pic (x : Portrait p k₀) := portrait x.core x.draw x.pins

def gallery (Y : Family P (CutNode p)) (k : Bool × Spin) : Family P (Portrait p k) where
  on s x := (active Y).on s x.core
  grow e h := (active Y).grow e h


def tags := Nat.card (Bool × Spin)

def fee (F : Fare) : Fare where
  margin := (readFee F).margin + tags
  steps := (readFee F).steps+1
  initial := F.initial
  gain := ⟨⟨fun n => (readFee F).gain (6*n)+5,fun _ _ h =>
    Nat.add_le_add_right ((readFee F).gain.mono (Nat.mul_le_mul_left 6 h)) _,
    fun _ => Nat.succ_pos _⟩,
    ((readFee F).gain.tame.comp ((Tame.const 6).mul Tame.var)).add (Tame.const 5)⟩

theorem fitting (r : Ready (fee F) P M w c) : Ready (readFee F) P M w c :=
  ⟨r.seen,(Nat.add_le_add_left (Nat.le_add_right ..) _).trans r.room,r.start,r.seed⟩

def article (F : Fare) (L : Envelope) (x : LargeCore p) :=
  (readFee F).gain (6*Core.size (fee F) (peak x)) * (9*L (peak x))

theorem tile (page : FullPage true 2 G) (cap : IsCappedSurface Globe Shat)
    (b : 2 ≤ n) (g : difficulty Shat ≤ n) (v : Mosaic.border.V.ncard ≤ n)
    (top : w.top = Core.top (fee (G n))) (r : Ready (fee (G n)) P M w c) (l : j ≤ 3) (k : apex ≤ w.step 2)
    (a : Rooted Y CutNode.rel M (chargeAt CutNode.size L)) (s₀ : Bool × Spin) :
    Posted w c ((active Y).subset (fun x => drawn x s₀)) (Records relates peak) M
      (2+(readFee (G n)).steps) (article (G n) L) := by
  have bill := funding (fitting r) l k a
  let d := fun y : Portrait p s₀ => peak y.core
  let q := (Ink.root : Ink p)
  have z : Posted w c (gallery Y s₀) (Records
      (fun x y => Pivot.flex (χ := Mosaic.scheme q) (upright _) x.pic y.pic) d)
      M (2+(readFee (G n)).steps) (fun x => article (G n) L x.core) := by
    refine bill.read (D := gallery Y s₀) (B₀ := Mosaic.oriented (Mosaic.orient s₀.1) q)
      (X := Portrait.pic) (time := d) (L := fun y => 9*L (d y))
      (z := fun y => 6*Core.size (fee (G n)) (d y))
      page b cap g v (fitting r) (bill.fixed ⟨Mosaic.orient s₀.1⟩)
      (fun _ => Or.inr ⟨_,fun _ h => h.1⟩) (fun _ h => h.2.1) (fun _ h => h.2.2)
      ((clock (fee (G n))).pre Portrait.core) (fun _ => Nat.mul_pos (by decide) (L.pos _)) ?_
    intro s x h
    have p := member L h x.order x.links
    refine ⟨?_,p.1,p.2,size (fee (G n)) _ _ _⟩
    rw [top]
    exact (Nat.le_add_right _ ((d x+1)*3)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))
  refine z.represent (fun x y => y.core = x) ?_ ?_
  · rintro s x ⟨u,m,c,h,r,t⟩
    exact ⟨⟨x,m,c,h,r,t⟩,u,rfl,le_rfl⟩
  rintro _ _ x y rfl rfl u
  exact u.imp (fun h => restore (x.head.trans y.head.symm) (upright_linear h)) id

end Plane
#print axioms Plane.tile

end
end SCG.Hardy
