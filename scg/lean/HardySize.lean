import HardyFuel
import HardyAssembly

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

open Relay
variable {n m : ℕ} {x : Base n}

def netSize (m : ℕ) := (volume m+1)^m
def space (m : ℕ) := netSize m * (volume m * Hardy.room m) + netSize m * 2

theorem space_elem : Elementary space :=
  let a : Elementary netSize := (volume_elem.add (Elementary.const 1)).pow Elementary.var
  (a.mul (volume_elem.mul room_elem)).add (a.mul (Elementary.const 2))

theorem call_size (e : n ≤ m) (p : x.val.count ≤ m) :
    Fintype.card ((grammar n).Calls x) ≤ volume m :=
  (Fintype.card_le_of_injective (fun t : (grammar n).Calls x => t.val)
    Subtype.val_injective).trans (body_count e p)

theorem below_rank (p : x.val.count ≤ m) (i : (grammar n).unfold.Pos x) :
    i.1.val.count ≤ m :=
  (Nat.le_add_left ..).trans (i.2.limit.trans p)

theorem net_count (e : n ≤ m) (p : x.val.count ≤ m) :
    Fintype.card ((grammar n).unfold.Pos x) ≤ netSize m :=
  unfold_bound (fun i => call_size e (below_rank p i)) p

namespace Builder
variable {B : Builder n}
local instance (B : Builder n) : ∀ x, Fintype (B.V x) := B.finite

theorem vertex_count (fit : FitBuilder B) (e : n ≤ m) (p : x.val.count ≤ m) :
    Fintype.card (B.V x) ≤ volume m * Hardy.room m :=
  (fit x (Hardy.room m) (body_limited e p).1).trans
    (Nat.mul_le_mul_right _ (body_count e p))

theorem encode_size (fit : FitBuilder B) (e : n ≤ m) (x : Slice n)
    (p : x.val.val.count ≤ m) : (B.encode x).1 ≤ space m :=
  net_bound (Q := B.V) (B.engine (unpack x))
    (fun i => vertex_count fit e (below_rank (x := unpack x) p i)) (net_count (x := unpack x) e p)

end Builder

#print axioms Builder.encode_size
#print axioms space_elem

end
end SCG.Hardy
