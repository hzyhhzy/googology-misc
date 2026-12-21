import ParenReduced
/-!
Walk back along the r-edges that are also first-row edges.
A protected interval will later show that the walk stays above
the original parent of b.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p : Nat}

inductive RunBack (P : Table h) (r : Nat) : Nat → Nat → Prop
| same (i : Nat) : RunBack P r i i
| prev {i j : Nat} : P.p i r = P.p i 1 → 0 < P.p i r →
    RunBack P r (P.p i r) j → RunBack P r i j

def bend (P : Table h) (r u : Nat) : Nat :=
  if _h : P.p u r = P.p u 1 ∧ 0 < P.p u r then P.bend r (P.p u r) else u
termination_by u
decreasing_by exact P.lt_of_ne (Nat.ne_of_gt _h.2)

def land (P : Table h) (b r u : Nat) :=
  if P.inheritAt b r u = P.take b then u else P.bend r u

theorem RunBack.path (c : RunBack P r u t) : Chain P r u t := by
  induction c with
  | same => exact .refl _
  | prev _ _ _ ih => exact .step ih

theorem RunBack.pos (c : RunBack P r u t) (hu : 0 < u) : 0 < t := by
  induction c with
  | same => exact hu
  | prev _ hp _ ih => exact ih hp

theorem RunBack.front (c : RunBack P r u t) : Chain P 1 u t := by
  induction c with
  | same => exact .refl _
  | prev e _ _ ih => exact .step (by rw [←e];exact ih)

theorem bend_spec (P : Table h) (r u : Nat) :
    RunBack P r u (P.bend r u) ∧
    ¬(P.p (P.bend r u) r = P.p (P.bend r u) 1 ∧ 0 < P.p (P.bend r u) r) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [bend]
    split
    · rename_i h
      obtain ⟨a,b⟩ := ih _ (P.lt_of_ne (Nat.ne_of_gt h.2))
      exact ⟨.prev h.1 h.2 a,b⟩
    exact ⟨.same _,by assumption⟩

theorem land_path (P : Table h) (b r u : Nat) : RunBack P r u (P.land b r u) := by
  unfold land
  split
  · exact .same _
  exact (P.bend_spec r u).1

structure Landing (P : Table h) (x b r u t : Nat) : Prop extends Skip P x b r u where
  topX : (P.take x).top = r
  deeper : b < P.p x 1
  route : RunBack P r u t
  clear : P.p b r < t

namespace Landing

theorem positive (w : Landing P x b r u t) : 0 < t := w.route.pos w.ux

theorem target (w : Landing P x b r u t) : Crown P b r t :=
  w.crown.low (w.mp.mono (Nat.le_trans (Nat.le_of_lt w.ub) w.crown.le)
    w.route.path (Nat.sub_le _ _)) w.positive

theorem change [R : Rank h] (w : Landing P x b r u t)
    (z : Segment P b x p x) (cap : Capped P b r p)
    (different : P.inheritAt b r t ≠ P.take b) :
    Advance P (P.stitch (P.inheritAt b r t) p) := by
  have c := w.target
  have st := w.before w.bx
  exact w.inheritMove z w.topX w.route.path w.positive c
    (c.attach st.ordinary w.clear (z.left.detached w.mp cap))
    ((c.equal_or_up st w.clear).resolve_left different)

theorem fall [R : Rank h] (w : Landing P x b r u t)
    (same : P.inheritAt b r t = P.take b) :
    Fall (P.take x) (P.inheritAt x r b) :=
  w.lowerFall w.topX w.route.path w.positive (w.target.eq.mp same)

end Landing
end BM.Table
