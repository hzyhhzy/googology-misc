import RiseBuild
/-! Prefix views. A high first child supplies the separating witness. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


structure Whole (P : Table h) (a m : Nat) (S : Spine) (T : Tail) : Prop
    extends Raw P a m S T where
  size : P.n = a+S.span

theorem Raw.whole (w : Raw P a m S T) : Whole (P.take (a+S.span)) a m S T :=
  ⟨w.cut,Nat.min_eq_left w.end_le⟩

theorem Seed.whole (w : Seed P a m S T) : Whole (fresh P a S T) a m S T :=
  ⟨w.raw,rfl⟩

namespace Whole

theorem tip (w : Whole P a m S T) : a+1 < P.n := by
  have := S.span_le;rw [w.size];omega

theorem twig (w : Whole P a m S T) : Twig P a := by
  refine ⟨by have := w.tip;omega,w.path (by omega) (Nat.le_of_lt w.tip) (Nat.le_of_eq w.size)⟩

theorem top (w : Whole P a m S T) : P.top = S.mass + T.len := by
  rw [Table.top,w.size,w.ctrl]

theorem live (w : Whole P a m S T) : P.Live := by
  unfold Live;rw [w.top];have := w.legal.mass_pos;omega

theorem firstRow (w : Whole P a m S T) : P.p P.n 1 = P.n-1 :=
  w.low (by have := w.tip;omega) (Nat.le_of_eq w.size)

theorem leaf (w : Whole P a m S T) (hr : 0 < r) : P.p P.n r = (S.leaf a T).get r := by
  rw [w.size,w.last hr]

theorem witness (w : Whole P a m S T) (o : P.Ordinary) (hd : 0 < d) (hu : d < S.depth) :
    Witness P a d a (a+1) :=
  ⟨w.pos,hd,Nat.le_refl _,Nat.lt_succ_self _,Nat.le_of_lt w.tip,w.first.low (by omega) hu,
    w.twig,w.path (Nat.le_refl _) w.le (Nat.le_of_eq w.size),o.marked⟩

theorem body (l : Whole Q a m S U₀) (w : Whole P a m (.more d b S) T)
    (hi : a < i) (hi' : i < Q.n) (hr : 0 < r) :
    P.p (i+1) r = move a 1 (Q.p i r) := by
  have h1 := l.size
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  have hu : i < S.span := by omega
  have hx : 0 < i := by omega
  rw [show a+i+1 = a+1+i by omega,w.advance.head hx hu hr,l.head hx hu hr]
  by_cases e : r ≤ S.atDepth i
  · rw [if_pos e,if_pos e,move_ge (by omega : a ≤ a+i-1)];omega
  rw [if_neg e,if_neg e,move_lt w.pos]

theorem recent (l : Whole Q a m S U₀) (w : Whole P a m (.more d b S) T)
    (hr : 0 < r) (hs : r ≤ S.mass) :
    P.p P.n r = move a 1 (Q.p Q.n r) := by
  rw [w.leaf hr,Spine.leaf,l.leaf hr,move_ge (Nat.le_of_lt (S.leaf_range a U₀ hr hs).1),
    S.leaf_up _ _ _ _ hr hs]

theorem cutBack (l : Whole Q a m S U₀) (w : Whole P a m (.more d b S) T)
    (ll : ∀ i, 0 < i → i ≤ b → U₀.get i = a)
    (hs : S.mass < r) (he : r ≤ S.mass+b) :
    P.p P.n r = move a 1 (Q.p Q.n r) := by
  rw [w.leaf (by omega : 0 < r),Spine.leaf,l.leaf (by omega : 0 < r),
    S.leaf_back _ _ hs,S.leaf_back _ _ hs,T.front (by omega) (by omega),ll _ (by omega) (by omega),
    move_self]

theorem jump (l : Whole Q a m S (T.push a b)) (w : Whole P a m (.more d b S) T)
    (hs : S.mass+b < r) :
    P.p P.n r = T.get (r-(S.mass+b)) ∧ Q.p Q.n r = T.get (r-(S.mass+b)) := by
  constructor
  · rw [w.size,w.back (by rw [Spine.mass];exact hs : (Spine.more d b S).mass < r),Spine.mass]
  rw [l.size,l.back (by omega : S.mass < r),T.back (by omega : b < r-S.mass),Nat.sub_sub]

end Whole
end BM.Table.Rise
