import SCGRelayKit

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
namespace Zone
open Graph.Cylinder
variable {z v : Zone n} {s : z.Point} {b : Bool}
abbrev Extra (s : z.Point) := Cell (Scale.m (z.D.budget s)) ⊕ Bool

def send (s : z.Point) : Extra s → Expr n
  | .inl _ => if e : s.1.tier.special = false then .tone (upper s e) else .dummy
  | .inr b =>
    if e : s.1.sat then
      if g : AtMost d1 (s.1.x.arm b) then .call (low s b g) else .dummy
    else if b then .height s.1.x.peak else .tone (actual s e)

def plug (z : Zone n) (p : z.Pt) : Expr n :=
  if h : p.2 ∈ (z.D.stamp p.1).carry then send p.1 h.choose
  else .addr ((z.D.stamp p.1).Address p.2)

inductive Allows (s : z.Point) : Expr n → Prop
  | first (a : ℕ × ℕ) : Allows s (.addr a)
  | none : Allows s .dummy
  | bound (h : Hue n) (u : z.Sub h.val) (k : h.val ≤ s.1.tier.colour) : Allows s (.tone h)
  | peak (m : ℕ) : Allows s (.height m)
  | var (x : Base n) (u : z.Sub x.val) : Allows s (.call x)

theorem sends (s : z.Point) (x : Extra s) : Allows s (send s x) := by
  cases x with
  | inl v =>
    rw [send]
    split
    · rename_i e
      exact .bound _ (ceilingBlock s e) le_rfl
    exact .none
  | inr b =>
    rw [send]
    split
    · split
      · exact .var _ (fork s b)
      exact .none
    split
    · exact .peak _
    exact .bound _ (header s) s.1.ok.head.1

theorem allows (z : Zone n) (p : z.Pt) : Allows p.1 (z.plug p) := by
  rw [plug]
  split
  · exact sends ..
  exact .first _

theorem plug_plain {x : Space s} (v : x ∉ (z.D.stamp s).carry) :
    z.plug (z.D.cell s x) = .addr ((z.D.stamp s).Address x) :=
  dif_neg v

theorem plug_pay (s : z.Point) (x : Extra s) :
    z.plug (z.D.cell s ((z.D.stamp s).pay x)) = send s x := by
  have h : (z.D.stamp s).pay x ∈ (z.D.stamp s).carry := ⟨x,rfl⟩
  let p := z.D.cell s ((z.D.stamp s).pay x)
  have e : p.2 ∈ (z.D.stamp p.1).carry := h
  change z.plug p = _
  rw [plug,dif_pos e]
  have k : h.choose = x := Sum.inr.inj ((z.D.stamp s).spot_inj h.choose_spec)
  exact congrArg (send s) k

theorem plug_mark (s : z.Point) (x : Cell (Scale.m (z.D.budget s)))
    (e : s.1.tier.special = false) : z.plug (marker pad s x) = .tone (upper s e) := by
  exact (plug_pay s (.inl x)).trans (by rw [send,dif_pos e])

theorem plug_actual (s : z.Point) (e : ¬s.1.sat) :
    z.plug (Tower.cell pad s false) = .tone (actual s e) :=
  (plug_pay s (.inr false)).trans (by simp [send,e])

theorem plug_peak (s : z.Point) (e : ¬s.1.sat) :
    z.plug (Tower.cell pad s true) = .height s.1.x.peak :=
  (plug_pay s (.inr true)).trans (by simp [send,e])

theorem plug_low (s : z.Point) (e : s.1.sat) (b : Bool)
    (l : AtMost d1 (s.1.x.arm b)) : z.plug (Tower.cell pad s b) = .call (low s b l) :=
  (plug_pay s (.inr b)).trans (by rw [send,dif_pos e,dif_pos l])

theorem plug_high (s : z.Point) (e : s.1.sat) (b : Bool)
    (l : ¬AtMost d1 (s.1.x.arm b)) : z.plug (Tower.cell pad s b) = .dummy :=
  (plug_pay s (.inr b)).trans (by rw [send,dif_pos e,dif_neg l])

#print axioms plug_pay
#print axioms allows
end Zone

end
end SCG.Relay
