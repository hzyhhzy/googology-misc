import ParenVeneer
/-!
Single-segment upper bound, in an arbitrary enlarged context.
The strict comparison is needed even in a one-column segment.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat} {F : Nat → Nat}
variable [R : Rank h]

theorem Piece.upper (w : Piece P m t u i j d y z s)
    (e : Emb (P.take (d+P.offset u i d-1)) Q f)
    (mq : Q.Marked) (mc : C.Marked) (path : Chain Q (m-1) (f i) a)
    (en : Renovate Q A (f i) m)
    (dpt : Depot C A B a (f i) m l)
    (tree : Veneer (P.chosen m t u d z s) B V (P.n-1) F)
    (old : ∀ x, x<u → f x=F x) (hit : F u=f i)
    (v : Walk P Y Q d j m k a f g)
    (hd : a+n=j+k) (sl : Slide C Y a n m) : Y ≺ʳ V := by
  have p := path.le
  have h := w.high
  have ip := sl.pos
  have ab := en.ay
  have ma := tree.marked.pre (dpt.pre.trans tree.pre)
  have prev : ∀ ⦃i r⦄, i<a ∨ i=a ∧ r<m → A.p i r=C.p i r := by
    intro x r hx;rw [dpt.pre.eq (by omega : x≤A.n),dpt.slide.old hx]
  have ok : ∀ ⦃x r⦄, x<a ∨ x=a ∧ r<m → Q.p x r=C.p x r := by
    intro x r hx
    rw [en.same (by unfold Safe;omega : Safe (f i) (m-1) r x),prev hx]
  obtain ⟨X,c⟩ := Cabin.build mc mq ip sl.le en.ax h w.height ok path
  obtain ⟨Y',b⟩ := Cabin.build mc ma ip sl.le en.ay h w.height prev
    (path.same fun _ _ hi => (en.same (.of_le hi (Nat.le_refl _))).symm)
  have l0 : d+P.offset u i d-1≤P.n := by rw [w.startAt];split <;> omega
  have fg : Emb ((P.segmentCap u i j d z s).take (d+P.offset u i d-1)) X f := by
    rw [w.trimmed.oldPart l0];exact e.extend c.pre
  have sl' := w.kin.hinge fg tree old hit (Nat.le_trans ab dpt.pre.le) (by
    intro x r hx
    rw [←c.pre.eq (Nat.le_trans hx.le en.ax),←dpt.pre.eq (Nat.le_trans hx.le en.ay),en.same hx])
  have mx := (fg.join w.kin.px).marked w.restore.my (by rw [join_take];exact c.mark)
  exact (w.raise e c v hd sl).thenWeak
    (c.recover b en dpt (X.join_pre _ _ _) tree.pre mx tree.marked sl')

end BM.Table
