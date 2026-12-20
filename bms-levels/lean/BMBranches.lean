import BMExternalFacts
/-!
For s>1 the failing column belongs to one of the anchor's first-row
child trees. That same child already begins in the very first copy.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h}

theorem Ordinary.region (o : P.Ordinary) (hy : y ≤ P.n) (c : Chain P 1 y a)
    (e : y < P.n → P.p (y+1) 1 ≤ a) : Region P a y := by
  refine ⟨c.le,hy,c,?_⟩
  intro x i hx hx' hi hi' path
  have := o.inside hx' path (by omega : i < y+1) hx
  have := e (by omega)
  omega

theorem Branch.before (w : Branch P a x b) (o : P.Ordinary) (hx : x ≤ P.n) :
    Region P a (b-1) := by
  have h1 := w.gt
  have h2 := w.path.le
  exact o.region (by omega) (o.forest hx w.ancestor (by omega) (by omega))
    (fun _ => by rw [Nat.sub_add_cancel (by omega : 1 ≤ b),w.edge];omega)

theorem Branch.after (w : Branch P a x b) (o : P.Ordinary) (hx : x ≤ P.n)
    (e : x < P.n → P.p (x+1) 1 < b) : Region P a x := by
  apply o.region hx w.ancestor
  intro h
  exact (w.before o hx).edge o.marked (by have := w.path.le;omega : b-1 < x+1)
    h (Nat.succ_pos _) (Nat.le_sub_one_of_lt (e h))

theorem Branch.cont (w : Branch P a x b) (o : P.Ordinary) (hx : x < P.n)
    (e : b ≤ P.p (x+1) 1) : Chain P 1 (x+1) b := by
  apply Chain.step
  exact o.forest (Nat.le_of_lt hx) w.path e (Nat.le_of_lt_succ (P.lt (Nat.succ_pos _) _))

namespace Stage

theorem along (w : Stage X C G d) (hs : 1 < G.top) (hi : i ≤ G.root+d*G.w) :
    X.p i 1 = (G.pump d).p i 1 := by
  have hl := w.left
  have hn := w.n
  by_cases e : i < X.n
  · exact w.prev e _
  have eq : C.n = G.root+d*G.w := by omega
  rw [show i=X.n by omega,(w.through eq).2 1 (Nat.le_of_lt hs),w.column eq,hn,eq]

theorem trailTo (w : Stage X C G d) : Chain X 1 X.n (G.root+d*G.w) := by
  rcases Nat.eq_or_lt_of_le w.left with eq|lt
  · rw [eq,←w.n];exact .refl _
  exact w.body_path lt

theorem escape (w : Stage X C G d) (hs : 1 < G.top) :
    Chain X 1 (G.root+d*G.w) G.root :=
  (w.live.pump_ret w.std.marked hs d).same fun _ _ hi => w.along hs hi

theorem nextHead (w : Stage X C G d) (hs : 1 < G.top) :
    Chain X 1 (G.root+d*G.w) G.n := by
  have g := w.live
  have hi : 1 ≤ d := w.pos
  have c := g.head_path w.std.marked hs hi (Nat.le_refl _)
  rw [Nat.one_mul,g.root_w,g.expand] at c
  exact c.same fun i _ h1 => by
    rw [w.along hs h1,drop_p (by rw [g.pump_n];have := g.lt;omega : i < (G.pump d).n)]

theorem sameFirst (w : Stage X C G d) (f : Stage Z C G d)
    (hs : 1 < G.top) (hi : i ≤ G.root+d*G.w) :
    Z.p i 1 = X.p i 1 :=
  (f.along hs hi).trans (w.along hs hi).symm

end Stage

def childStart (P X G : Table h) := P.child G.root X.n

namespace Pivot

theorem path (w : Pivot P X C G d) (hs : 1 < G.top) :
    Chain P 1 X.n G.root :=
  (w.trailTo.trans (w.escape hs)).pre w.beginX (Nat.le_refl _)

theorem branch (w : Pivot P X C G d) (hs : 1 < G.top) :
    Branch P G.root X.n (P.childStart X G) := (w.path hs).branch w.anchor

theorem b_le (w : Pivot P X C G d) (hs : 1 < G.top) : P.childStart X G ≤ G.n :=
  (w.branch hs).low ((w.trailTo.trans (w.nextHead hs)).pre w.beginX (Nat.le_refl _)) w.live.lt

theorem b_le_v (w : Pivot P X C G d) (hs : 1 < G.top) :
    P.childStart X G ≤ G.root+d*G.w := Nat.le_trans (w.b_le hs) w.le

theorem marked_tree (w : Pivot P X C G d) (hs : 1 < G.top) (f : Stage Z C G d) :
    Branch Z G.root Z.n (P.childStart X G) := by
  have e := w.branch hs
  have hb := w.b_le_v hs
  refine ⟨e.gt,?_,?_⟩
  · rw [w.sameFirst f hs hb,w.beginX.eq (Nat.le_trans hb w.hv),e.edge]
  apply f.trailTo.trans
  have c := e.path.squeeze (w.trailTo.pre w.beginX (Nat.le_refl _)) hb
  exact c.same fun _ _ hi => (w.sameFirst f hs hi).trans (w.beginX.eq (Nat.le_trans hi w.hv) _)

end Pivot
end BM.Table
