import ParenSmallTree
/-!
Two occurrences in a common period. To move the anchor
again, only the low paths between them have to be checked.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Stand.link (v : Stand Q X U a b m) (w : Stand Q X V a c m)
    (bc : b≤c) (path : ∀ r, r<m → Chain V r c b) : Slide U V b (c-b) m := by
  have ab := v.le
  have n := v.n
  have z := w.n
  have p := v.pos
  refine ⟨by omega,v.bn,by omega,?_,?_,?_,?_⟩
  · intro i r h
    rw [v.atPoint h,w.atPoint (by omega : i<c ∨ i=c ∧ r<m)]
  · intro r hr;rw [Nat.add_sub_of_le bc,w.high hr,v.high hr]
  · intro r hr;rw [Nat.add_sub_of_le bc];exact path _ hr
  intro i hi hu r
  have l : a<i-(b-a) := by omega
  have u : i-(b-a)≤X.n := by omega
  have old := v.slide.copy l u r
  have new := w.slide.copy l u r
  rw [show i-(b-a)+(b-a)=i by omega] at old
  rw [show i-(b-a)+(c-a)=i+(c-b) by omega] at new
  rw [old,new,show c-a=b-a+(c-b) by omega,←move_move,Nat.add_sub_of_le ab]

theorem Slide.imageLower (s : Slide X Y b d m) (l : X.Live) (b0 : X.root=b)
    (low : X.top<m) (hd : 0<d) : Image X Y.lower b m (move b d) := by
  have p := s.pos
  have lt : b<X.n := b0 ▸ l.lt
  have y := s.emb.live l (by rw [move_ge s.le,s.len])
  have endAt : move b d X.n=Y.n := by rw [move_ge s.le,s.len]
  have bt := Nat.lt_of_lt_of_le (show b+d<X.n+d by omega) (Nat.le_of_eq s.len.symm)
  have top := s.top_eq lt
  have root := s.root_eq lt l
  rw [b0,move_self] at root
  have before : ∀ ⦃i r j⦄, i<Y.n → Chain Y r i j → Chain Y.lower r i j :=
    fun _ _ _ hi c => c.same fun _ _ h => lower_old (Nat.lt_of_le_of_lt h hi) _
  refine ⟨p,s.le,by rw [endAt,y.lower_n],fun _ _ h _ => move_mono h,
    fun _ h => move_lt h _,?_,?_⟩
  · intro r hr;rw [move_self];exact before bt (s.low hr)
  intro i r hi hr
  rcases Nat.eq_or_lt_of_le hi with h|h
  · subst i
    rw [endAt]
    rcases Nat.lt_trichotomy r X.top with h|h|h
    · left
      apply Chain.step
      rw [y.lower_parent (by omega : r<Y.top),←endAt,move_ge s.le,s.copy lt (Nat.le_refl _)]
      exact .refl _
    · subst r
      right
      refine ⟨rfl,rfl,low,l.root_eq.symm.trans b0,?_⟩
      apply Chain.step
      rw [y.lower_inherit (Nat.le_of_eq top),root]
      exact before (Nat.lt_of_le_of_lt (Y.le _ _) bt)
        ((s.low low).next (by omega))
    left;rw [top_zero h,move_lt p];exact .zero _ _ _
  exact .inl (before (by rw [←endAt];exact move_mono h) (s.emb.edge hi r hr))

end BM.Table
