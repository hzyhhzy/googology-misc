import ParenPower
/-!
Group copies of a first-row expansion. Use one for the original
block and a fixed number of further copies to supply the gap.
No first-row preorder on the background is required.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {Z U V : Table h} {f g : Nat → Nat}

structure Grouping (P Q X Y : Table h) (t a p l : Nat) (f g : Nat → Nat) : Prop
    extends Slot P Q a h p a where
  mp : P.Marked
  mq : Q.Marked
  lhs : Rebase X (P.take p) t a f
  rhs : Rebase Y Q t a g
  same : ∀ i, i ≤ t → f i = g i
  old : X.take t = Y.take t
  my : Y.Marked
  lenY : Y.n = t+1
  topY : Y.top = 1
  path : Desc (Y.expand l) X

namespace Grouping

theorem next (e : Grouping P Q X Y t a p l f g) : Q.n = a+1 := by
  have := e.lenY
  have := e.rhs.length
  omega

theorem nt (e : Grouping P Q X Y t a p l f g) : a < Q.n := e.next.symm ▸ Nat.lt_succ_self _

theorem liveQ (e : Grouping P Q X Y t a p l f g) : Q.Live := by
  unfold Live
  rw [e.rhs.top_eq (by have := e.lenY;omega),e.topY];omega

theorem raised (e : Grouping P Q X Y t a p l f g)
    (x : Slide P U u d m) (y : Slide Q V u d m) (hu : u ≤ a)
    (slot : Slot U V (a+d) h (p+d) (a+d)) (mu : U.Marked) (mv : V.Marked) :
    Grouping U V X Y t (a+d) (p+d) l (move u d ∘ f) (move u d ∘ g) :=
  ⟨slot,mu,mv,e.lhs.slide (x.cut (Nat.le_trans hu e.left) e.le) hu,e.rhs.slide y hu,
    fun i hi => congrArg (move u d) (e.same i hi),e.old,e.my,e.lenY,e.topY,e.path⟩


variable [R : Rank h]

theorem supply (e : Grouping P Q X Y t a p l f g)
    (w : Slot U (Q.expand k) a h p a) (eq : U.take p = P.take p) :
    U ≼ʳ Q.expand (l+k) := by
  have nt : t < Y.n := by have := e.lenY;omega
  have hq := e.liveQ
  have mq := e.mq
  have v := hq.free_power ((e.rhs.top_eq nt).trans e.topY) e.next l k
  obtain ⟨F,up,rel⟩ := e.rhs.step_fit nt mq l
  have ty : t ≤ (Y.expand l).n := by have := Y.drop_le l;omega
  have pre := Q.expand_pre (by omega : l ≤ l+k)
  have top : Emb (Y.expand l) ((Q.expand (l+k)).take (Q.expand l).n) F := by
    rw [pre.take_eq];exact up
  have mu := w.marked (mq.expand _) (by rw [eq];exact e.mp.take _)
  have b : Rebase X (U.take p) t a f := by rw [eq];exact e.lhs
  apply w.cover_desc v mu (mq.expand _) (mq.expand _) b top
    (fun i hi => (e.same i hi).trans (rel i (by omega)).symm)
    _ ty (by rw [take_expand nt,e.old]) (e.my.expand _) e.path
  intro _
  rw [rel _ nt,e.rhs.index (by omega : 0 < 1) nt]
  omega

theorem terms (e : Grouping P Q X Y t a p l f g) (k : Nat) :
    ∃ j, P.expand k ≼ʳ Q.expand j := by
  induction k generalizing P Q f g a p with
  | zero =>
    have le := e.nt
    have := e.size
    rw [expand_zero]
    refine ⟨l+0,e.supply (k := 0) (by rw [expand_zero];exact e.toSlot.drop le) ?_⟩
    exact take_drop (by omega : p < P.n)
  | succ k ih =>
    have hq := e.liveQ
    have hp := e.live e.nt hq
    have ha := e.nt
    have hs := e.size
    have ep : p < P.n := by omega
    have cut : Q.root ≤ a := by have := e.next;have := hq.lt;omega
    have root := e.roots ha hq
    have hu : P.root ≤ a := by
      have f := root.symm.same (by omega)
      omega
    have o := e.flip.outer ep hp e.mp (Nat.le_trans hu e.left)
    have d := e.raised (hp.slide e.mp) o.slide hu o.second.flip
      (e.mp.turn hp) (o.marked e.mq)
    obtain ⟨j,shifted⟩ := ih d
    have inQ : a < Q.turn.root := by rw [hq.turn_root];omega
    have w := o.first.flip.exp_inside (by rw [turn_n];omega) hq.turn inQ j
    have es : ((Q.blend P).expand j).take p = P.take p := by
      rw [take_expand (Nat.lt_trans ep o.short)]
      exact take_same _ (by have := o.short;omega) (by omega) fun _ hi => o.old (by omega)
    have eq : ∀ n, Q.turn.expand n = Q.expand (1+n) :=
      fun n => hq.expand_add 1 n
    rw [eq] at w
    have old := e.supply w es
    rw [show k+1=1+k by omega,←hp.expand_add]
    exact ⟨_,shifted.trans old⟩

theorem rank (e : Grouping P Q X Y t a p l f g) : P ≼ʳ Q := by
  apply Weak.of_terms
  intro k _
  obtain ⟨j,u⟩ := e.terms k
  exact u.thenBelow (expand_below e.liveQ.npos _)

end Grouping

end BM.Table
