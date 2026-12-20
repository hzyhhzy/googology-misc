import BMAction
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h}

theorem Slot.restrict (w : Slot P Q b t p q) (hb : a ≤ b)
    (e : P.take a = Q.take a) (lim : Detached Q a s q) : Slot P Q a s p q := by
  refine ⟨Nat.le_trans hb w.left,Nat.le_trans hb w.right,w.le,w.ge,w.len,
    fun v => common_initial e v.le _,?_⟩
  intro u hu hv r hr
  rcases w.tail hu hv r hr with ⟨eq,sa⟩|f
  · rw [eq]
    exact Link.fixed (lim.safe (by omega) hv hr (by rw [←eq];exact Nat.le_trans sa.le w.right))
  exact .inr f

theorem Slot.ordinary_of_prefix (w : Slot P Q a s p U.n) (o : P.Ordinary)
    (path : Chain P 1 p a) (hs : 0 < s) (head : Pre U Q) (new : U.Ordinary)
    (ret : Chain U 1 U.n a) (bridge : Chain U (s+1) a (P.p a (s+1))) : Q.Ordinary :=
  w.flip.ordinary o (by rw [head.take_eq];exact new)
    (w.end_begin o (fun _ => ret.pre head (Nat.le_refl _)) (fun _ => path) hs)
    (bridge.pre head w.right)

theorem Stage.returns (w : Stage Z C G d) :
    Chain (Z.quotient G d) 1 (Z.quotient G d).n G.root := by
  have c := w.fromAnchor.path
  rw [Nat.sub_add_cancel w.live.pos] at c
  exact c

structure Adjusted (P Q X Z C G : Table h) (d : Nat) : Prop extends Action P X Z C G d where
  slot : Slot P Q G.root G.top (P.retain X Z G d) (Z.quotient G d).n
  fresh : Pre (Z.quotient G d) Q

theorem Action.rewrite (w : Action P X Z C G d)
    (cap : P.Capped G.root G.top (P.retain X Z G d)) :
    Adjusted P (P.edited X Z G d) X Z C G d :=
  ⟨w,(w.region.detached w.original.marked cap).slot w.z.extent.1 (fun _ _ e => w.fix e),
    P.stitch_pre _ _⟩

namespace Adjusted

theorem ordinaryQ (w : Adjusted P Q X Z C G d) : Q.Ordinary :=
  w.slot.ordinary_of_prefix w.original w.region.path w.live w.fresh
    w.z.proper w.z.returns w.aligned

theorem bigger (w : Adjusted P Q X Z C G d) : P ≺ₗ Q := w.up w.fresh

theorem plain [R : Rank h] (w : Adjusted P Q X Z C G d)
    (e : ¬ P.Active X Z G d) : Q ≼ʳ P := by
  obtain ⟨eq,len,_⟩ := w.closed e
  apply w.slot.flip.image (f := move G.root (d*G.w)) w.ordinaryQ.marked w.original.marked
  rw [w.fresh.take_eq,len,w.beginX.take_eq,eq]
  exact w.toStage.image

theorem desc_front (w : Adjusted P Q X Z C G d)
    (e : P.Active X Z G d) :
    P.take (P.retain X Z G d) = G.take (P.retain X Z G d) := by
  rw [retain,if_pos e]
  have h1 := w.b_le w.highRow
  have h2 := w.cut.gt
  have h3 := w.cut.path.le
  have h4 := w.beginX.le
  apply take_same _ (by omega) (by omega)
  intro i hi r
  rw [←w.beginX.eq (by omega : i ≤ X.n),w.prior (by omega : i < G.n)]

end Adjusted
end BM.Table
