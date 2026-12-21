import ParenMoveTrail
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- A partial cover up to, but excluding, the controlling edge. -/
structure Approach (X Z : Table h) (a s : Nat) (g : Nat → Nat) : Prop where
  pos : 0<a
  before : a<X.n
  bound : g X.n≤Z.n
  mono : ∀ ⦃x y⦄, x<y → y≤X.n → g x<g y
  old : ∀ ⦃x⦄, x<a → g x=x
  touch : ∀ ⦃r⦄, r<s → Chain Z r (g a) a
  path : ∀ ⦃x r⦄, x≤X.n → 0<r → (x=X.n → r<s) → Chain Z r (g x) (g (X.p x r))

theorem Trail.attach (w : Trail X V a b p d j s g)
    (free : Detached X a m p) (ab : a≤b) (bd : b<d) (jv : j≤V.n) (sm : s≤m)
    (stand : Slide (X.take p) A a (b-a) m)
    (slot : Hinge Z V b m A.n (d-1)) (pre : Pre A Z)
    (back : Chain Z m (Z.p b m) (V.p b m)) :
    ∃ F, Approach X Z a s F ∧ F a=b ∧ F X.n=A.n+(j-(d-1)) := by
  let F := fun x => if x≤p then move a (b-a) x else A.n+(g x-(d-1))
  have ax := free.base
  have l := w.wide
  have ap := stand.pos
  have pn : (X.take p).n=p := Nat.min_eq_left (Nat.le_of_lt l)
  have an : A.n=p+(b-a) := stand.len.trans (by rw [pn])
  have low : ∀ ⦃x⦄, x≤p → F x=move a (b-a) x := fun _ h => if_pos h
  have high : ∀ ⦃x⦄, p<x → F x=A.n+(g x-(d-1)) := fun _ h => if_neg (by omega)
  have last : F X.n=A.n+(j-(d-1)) := by rw [high l,w.last]
  have rel : ∀ ⦃x r⦄, x≤X.n → (x≤p → Safe a m r x) →
      Link b m A.n (d-1) r (F x) (g x) := by
    intro x r hx e
    by_cases old : x≤p
    · rw [low old]
      rcases e old with lt|⟨rfl,h⟩
      · rw [move_lt lt,w.old _ lt];exact .fixed (.inl (by omega))
      rw [move_self,Nat.add_sub_of_le ab,w.anchor]
      exact .fixed (.of_le (Nat.le_refl _) (by omega))
    have dx := w.start (by omega : p<x) hx
    rw [high (by omega : p<x)]
    exact .inr ⟨g x-(d-1),by omega,rfl,by omega⟩
  have z := slot.size
  have dg := w.start l (Nat.le_refl _)
  rw [w.last] at dg
  refine ⟨F,⟨ap,by omega,by omega,?_,?_,?_,?_⟩,by rw [low ax,move_self,Nat.add_sub_of_le ab],last⟩
  · intro x y xy yn
    by_cases h : y≤p
    · rw [low h,low (by omega : x≤p)];exact move_mono xy
    have dy := w.start (by omega : p<y) yn
    rw [high (by omega : p<y)]
    by_cases a0 : x≤p
    · rw [low a0];unfold move;split <;> omega
    rw [high (by omega : p<x)];have := w.mono (by omega : p<x) xy yn;omega
  · intro x hx;rw [low (by omega : x≤p),move_lt hx]
  · intro r hr;rw [low ax,move_self];exact (stand.low (by omega : r<m)).pre pre (by omega)
  intro x r hx hr lo
  by_cases e : x≤p
  · rw [low e,low (Nat.le_trans (X.le _ _) e),←X.take_p e]
    exact (stand.emb.extend pre).edge (by omega) r hr
  have px : p<x := by omega
  exact slot.linked (Nat.le_trans (w.stop px hx) jv) hr back (rel hx (by omega))
    (rel (Nat.le_trans (X.le _ _) hx) (free.safe px hx hr)) (w.path px hx hr lo)

end BM.Table
