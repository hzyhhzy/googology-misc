import BMSlotOps
/-!
Insertion can be weakened by a cover or by transported descent. In
particular an active, repeatable prefix can be replaced by a detached
subtree dominated by it.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

theorem Rebase.alias (e : Rebase X P t a f) (h : ∀ i, i ≤ t → f i = g i)
    (hu : ∀ i, t < i → i ≤ X.n → g i = a+(i-t)) : Rebase X P t a g := by
  have eq : ∀ i, i ≤ X.n → g i = f i := by
    intro i hi
    by_cases he : i ≤ t
    · exact (h i he).symm
    rw [hu _ (by omega) hi,e.place (by omega) hi]
  refine ⟨e.toEmb.congr eq,e.source,by rw [eq _ e.source];exact e.front,e.length,
    fun hi hi' => hu _ hi hi',?_⟩
  intro i hi hi' r hr
  rw [eq _ hi',eq _ (Nat.le_trans (X.le _ _) hi'),e.exact hi hi' _ hr]

theorem Rebase.on_take (e : Rebase X P t a f) :
    Rebase X (P.take P.n) t a f := by rw [P.take_all (Nat.le_refl _)];exact e

variable [R : Rank h]

theorem Slot.reduce (w : Slot P Q a h p a) (mq : Q.Marked)
    (z : Pre Z Q) (ha : a < Z.n) (hz : Z.n < Q.n)
    (act : Chain Q 1 (Z.n+1) (a+1))
    (ec : Emb (P.take p) Z f) (fr : ∀ i, i ≤ a → f i = i) : P ≼ʳ Q := by
  have rep := duplicate mq ha hz act
  have slot := w.trans rep.flip
  have e : Emb (P.take p) (((Q.take Z.n).insert Q a).take Z.n) f := by
    rw [z.take_eq,((Z.insert_pre Q a).take_eq)]
    exact ec
  exact ((slot.emb e fr).rank rep.markP).trans rep.rank.1

theorem Slot.absorb (w : Slot P Q a h p a) (mp : P.Marked) (mq : Q.Marked)
    (b : Rebase X (P.take p) t a f)
    (z : Pre Z Q) (ha : a < Z.n) (hz : Z.n < Q.n)
    (act : Chain Q 1 (Z.n+1) (a+1))
    (up : Emb Y Z g) (same : ∀ i, i ≤ t → f i = g i)
    (sep : t < Y.n → a < g (t+1)) (ty : t ≤ Y.n)
    (old : X.take t = Y.take t) (my : Y.Marked) (desc : Desc Y X) :
    P ≼ʳ Q := by
  have hfront : Emb (Y.take t) (Q.take a) f := by
    have k := b.background
    rw [take_take,Nat.min_eq_right w.left,w.common,old] at k
    exact k
  have hsize : (Q.take a).n = a := Nat.min_eq_left w.ge
  have c := hfront.join ty
  rw [hsize] at c
  let U := (Q.take a).join Y t f
  have front : Pre (Q.take a) U := join_pre _ _ _ _
  have ubg : U.take a = Q.take a := by
    have e := front.take_eq
    rw [hsize] at e
    exact e
  have mu : U.Marked := c.marked my (by rw [ubg];exact mq.take _)
  have restore := c.restore (Q := Z)
    (by rw [ubg,←z.small (Nat.le_of_lt ha)];exact Z.take_pre _) up
    (fun i hi => (retarget_old hi _ _).trans (same _ hi)) sep
  have iv := insert_slot front w.ge
  have mv := insert_marked front w.ge mu mq
  have hp := (U.insert_pre Q a).take_eq
  have low : U.insert Q a ≼ʳ Q := by
    apply iv.reduce mq z ha hz act (f := combo t a id g)
    · rw [hp];exact restore
    exact fun _ hi => combo_old hi
  refine Weak.trans ((w.trans iv.flip).transport mp mv b
    (g := retarget t a f) ?_ old (fun i hi => (retarget_old hi _ _).symm) my desc) low
  rw [hp]
  exact c

end BM.Table
