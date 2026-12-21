import ParenLaunch
/-!
At the earliest possible rise, every intermediate node
must have an m-parent at or above t. Thus the new last
column still has ordinary parents.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

structure Bloom (P : Table h) (n t m x : Nat) : Prop extends Rise P n t m x where
  near : Chain P m (P.p x (m-1)) t

theorem Launch.reject (w : Launch P n t m x) (hi : n≤i) (hx : i<x)
    (c : Chain P (m-1) i t) (small : P.p i m<t) (ld : Lead P (m-1) i x) : False := by
  have le := Nat.le_trans (Nat.le_of_lt hx) w.up
  have h := w.high
  have f := ld m (by omega) (by intro;omega)
  rw [w.cell] at f
  have eq := Nat.le_antisymm (w.left_parent c le small) f
  have g := w.top_order hi le c eq
  apply w.early hi hx c
  intro s hs
  induction s using Nat.strongRecOn with
  | ind s ih =>
    apply Nat.le_antisymm
    · exact g.lead s hs fun j hj hj' => ih _ hj' hj
    rw [←w.tie s hs]
    exact ld s hs fun j hj hj' => (w.tie _ hj).trans (ih _ hj' hj).symm

theorem Launch.inner (w : Launch P n t m x) (hx : i<x)
    (c : Chain P (m-1) x i) (hi : t<i) : t ≤ P.p i m := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨a,b⟩ := w.down c hi
  have le := Nat.le_trans (Nat.le_of_lt hx) w.up
  have eq := Nat.le_antisymm (w.left_parent b le h) (w.right_parent c hi)
  apply w.reject a hx b h
  have p : P.Pair (m-1) i x := by
    refine ⟨by have := w.height;have := w.high;omega,by omega,hx,w.up,c,?_⟩
    rw [Nat.sub_add_cancel w.crown.row,w.cell,eq]
  exact (w.order w.lo (.inr (.inl a)) p).lead

theorem Launch.bloom (w : Launch P n t m x) : Bloom P n t m x := by
  refine ⟨w.toRise,?_⟩
  apply Decidable.byContradiction
  intro bad
  obtain ⟨i,c,a,b⟩ := w.mp.find_jump w.crown.row w.up
    (.one _ _ x) (w.path.next (Nat.ne_of_gt w.lt)) bad
  exact Nat.not_le_of_lt b (w.inner
    (Nat.lt_of_le_of_lt c.le (P.lt (by have := w.lt;omega) _)) (.step c) a)

theorem Crown.plain (c : Crown P x m t) (o : P.Ordinary)
    (path : Chain P m (P.p x (m-1)) t) : (P.capAt x m t).Ordinary := by
  have earlier : ∀ a b r, a<x → Chain P r a b → Chain (P.capAt x m t) r a b :=
    fun _ _ _ h z => z.same (fun _ _ u => c.prior (Nat.lt_of_le_of_lt u h) _)
  intro i hi r
  rw [c.n] at hi
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    rcases Nat.lt_trichotomy (r+1) m with l|e|h
    · rw [c.beforeRow (by omega : r<m),c.beforeRow l]
      exact earlier _ _ _ (P.lt (by have := c.lt;omega) _) (o _ c.le r)
    · rw [c.beforeRow (by omega : r<m),e,c.hit,show r=m-1 by omega]
      exact earlier _ _ _ (P.lt (by have := c.lt;omega) _) path
    rw [c.above h];exact .zero _ _ _
  rw [c.prior lt,c.prior lt]
  exact earlier _ _ _ (Nat.lt_of_le_of_lt (P.le _ _) lt)
    (o _ (Nat.le_trans hi c.le) r)

namespace Bloom

theorem middle (w : Bloom P n t m x) (hx : i<x) (p : Chain P (m-1) x i)
    (gt : t<i) : Chain P m i t := by
  have d := w.ord.interval (Nat.le_trans (P.le x (m-1)) w.up) (r := m-1)
    (by rw [Nat.sub_add_cancel w.crown.row];exact w.near : Chain P (m-1+1) (P.p x (m-1)) t)
    (p.next (Nat.ne_of_gt hx)) (Nat.le_of_lt gt)
  rw [Nat.sub_add_cancel w.crown.row] at d
  exact d

theorem clear (w : Bloom P n t m x) (hx : i<x) (p : Chain P (m-1) x i)
    (gt : t<i) : t≤P.p i m :=
  ((w.middle hx p gt).next (Nat.ne_of_gt gt)).le

theorem band (w : Bloom P n t m x) : Band (P.capAt x m t) n t m := by
  have c := w.crown
  have ht := w.before
  have a := w.up
  refine ⟨c.plain w.ord w.near,w.pos,ht,by rw [c.n];exact w.lo,
    by rw [c.n];have := w.width;omega,?_,?_⟩
  · intro i hi hu
    rw [c.n] at hu
    rcases Nat.eq_or_lt_of_le hu with e|l
    · rw [e,c.beforeRow w.high];exact w.first w.lo w.up
    rw [c.prior l];exact w.first hi (by omega)
  intro i j hi hu hj
  rw [c.n] at hu
  rcases Nat.eq_or_lt_of_le hu with e|l
  · subst i
    rcases Nat.lt_trichotomy j m with lt|eq|gt
    · rw [c.beforeRow lt];exact w.outer hi a hj
    · rw [eq,c.hit];exact fun _ => .of_le (Nat.le_refl _) (Nat.le_refl _)
    rw [c.above gt];exact fun _ => .zero _ _ _
  rw [c.prior l];exact w.outer hi (by omega) hj

end Bloom
end BM.Table
