import ParenBandRoll
/-!
When the cut lies in the frozen prefix, a comparison in the
first new copy only reads the frozen prefix. In particular,
descendant probes stop before reaching column n in the source.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Fair.oldRival (w : Fair P n t m) (e : Pre Q (P.expand k))
    (cap : Q.n+t<n+n) (d : P.Aligned a b i k) (old : P.root<n) (hi : 0<i)
    (v : (P.take (n-1)).Rival a b) :
    Q.Rival (move P.root (i*P.w) a) (b+i*P.w) := by
  intro x hx he st mt s hs er
  have ab := d.lt
  have le := w.start
  have short : b+x<n := w.old d.live old hi (by omega)
  have ep := Nat.le_trans he e.le
  have right : ∀ j, 0<j → j≤x → ∀ r, Q.p (b+i*P.w+j) r =
      move P.root (i*P.w) ((P.take (n-1)).p (b+j) r) := by
    intro j hj hj' r
    rw [e.eq (by omega : b+i*P.w+j ≤ Q.n),d.right hj (by omega) (.inl (by omega)),
      P.take_p (by omega : b+j≤n-1)]
  have left : ∀ j, 0<j → j≤x → ∀ r,
      move (move P.root (i*P.w) a) (b+i*P.w-move P.root (i*P.w) a)
        (Q.p (move P.root (i*P.w) a+j) r) =
      move P.root (i*P.w) (move a (b-a) ((P.take (n-1)).p (a+j) r)) := by
    intro j hj hj' r
    have h : move P.root (i*P.w) a≤b+i*P.w := by unfold move;split <;> omega
    rw [e.eq (by omega : move P.root (i*P.w) a+j≤Q.n),d.left hj (by omega),
      P.take_p (by omega : a+j≤n-1)]
  rw [right _ hx (Nat.le_refl _),left _ hx (Nat.le_refl _),move_le_iff]
  apply v _ hx (by rw [take_n];omega) _ _ s hs
  · intro j hj hj'
    apply (move_eq_iff (u := P.root) (d := i*P.w)).mp
    rw [←right _ hx (Nat.le_refl _),←left _ hx (Nat.le_refl _),er _ hj hj']
  · intro j hj hj'
    have h := st _ hj hj'
    rw [right _ hj hj'] at h
    exact move_le_iff.mp (Nat.le_trans (move_high P.root (i*P.w) b) h)
  intro j hj hj' r hr
  apply (move_eq_iff (u := P.root) (d := i*P.w)).mp
  rw [←right _ hj (Nat.le_of_lt hj'),←left _ hj (Nat.le_of_lt hj'),mt _ hj hj' _ hr]

theorem Fair.oldMirror (w : Fair P n t m) (v : Pre Q (P.expand k))
    (cap : Q.n+t<n+n) (d : P.Aligned a b i k) (old : P.root<n) (hi : 0<i)
    (e : Q.Pair r x (b+i*P.w)) (pos : 0<a) (c : Chain P r b a)
    (ea : ∀ s, r<s → (P.expand k).p x s=move P.root (i*P.w) (P.p a s))
    (eb : ∀ s, r<s → (P.expand k).p (b+i*P.w) s=move P.root (i*P.w) (P.p b s))
    (adj : Q.Rival (move P.root (i*P.w) a) (b+i*P.w) → Q.Rival x (b+i*P.w)) :
    Q.InOrder r x (b+i*P.w) := by
  have ab := d.lt
  have le := w.start
  have g := e.le
  have f := e.lt
  have small : b<n := w.old d.live old hi (by omega)
  have c0 : b ≤ (P.take (n-1)).n := by rw [take_n];omega
  apply mirror_order (u := P.root) (d := i*P.w) (w.frozen.order (Nat.zero_le _))
    e pos ab c0 (c.cut (P.take_pre _) c0)
  · intro s hs;rw [v.eq (by omega : x≤Q.n),ea _ hs,P.take_p (by omega : a≤n-1)]
  · intro s hs;rw [v.eq g,eb _ hs,P.take_p (by omega : b≤n-1)]
  exact fun z => adj (w.oldRival v cap d old hi z)

end BM.Table
