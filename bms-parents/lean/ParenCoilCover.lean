import ParenCoil
/-!
The old last column can be placed at the end of a group.
Its low rows pass through the first seam, whose parents are
the original low parents.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Live.coil_prev (l : P.Live) (k : Nat) (hi : i<P.n) (r : Nat) :
    (P.coil k).p i r=P.p i r := by
  rw [l.coil_old (by rw [l.coil_n];omega : i<(P.coil k).n),expand_old hi]

theorem Live.coil_return (l : P.Live) (mp : P.Marked) (k : Nat) (hr : r<P.top) :
    Chain (P.coil k) r (P.coil k).n P.n := by
  have c := l.head_path mp hr (by omega : 0+1≤k+1) (Nat.le_refl _)
  rw [l.head_succ,l.head_succ,Nat.zero_mul,Nat.add_zero,←l.coil_n k] at c
  apply c.same
  intro x _ hi
  rcases Nat.eq_or_lt_of_le hi with e|lt
  · subst x
    rw [l.coil_last k hr,l.coil_n,l.seam_low (Nat.le_refl _) hr]
  rw [l.coil_old lt]
  exact (P.expand_pre (Nat.le_succ k)).eq
    (by rw [←l.coil_drop,drop_n];omega) r

theorem Live.coil_edge (l : P.Live) (mp : P.Marked) (k r : Nat) :
    Chain (P.coil k) r (P.coil k).n (P.p P.n r) := by
  rcases Nat.lt_trichotomy r P.top with lt|e|gt
  · have f := l.coil_return mp k lt
    apply f.trans
    apply Chain.step
    suffices (P.coil k).p P.n r=P.p P.n r by rw [this];exact .refl _
    by_cases z : k=0
    · subst k
      have q := l.coil_last 0 lt
      rw [l.coil_n,Nat.zero_mul,Nat.add_zero,move_zero] at q;exact q
    have a := Nat.mul_le_mul_right P.w (by omega : 1≤k)
    rw [Nat.one_mul] at a
    rw [l.coil_old (by rw [l.coil_n];have := l.wpos;omega : P.n<(P.coil k).n),
      l.expand_seam (by omega : 0<k),seam,if_pos lt]
  · subst r
    rw [←l.root_eq,←l.coil_root k,←l.coil_top k,(l.coil_live k).root_eq]
    exact .one _ _ _
  rw [top_zero gt];exact .zero _ _ _

theorem Live.coil_emb (l : P.Live) (mp : P.Marked) (k : Nat) :
    Emb P (P.coil k) (move P.n (k*P.w)) := by
  have f := l.npos
  refine ⟨move_lt f _,by rw [move_self,l.coil_n];omega,fun h _ => move_mono h,?_⟩
  intro x hx r hr
  rcases Nat.eq_or_lt_of_le hx with e|lt
  · subst x;rw [move_self,move_lt (P.lt f _),←l.coil_n];exact l.coil_edge mp k r
  rw [move_lt lt,move_lt (Nat.lt_of_le_of_lt (P.le _ _) lt),←l.coil_prev k lt]
  exact .one _ _ _

theorem Trunk.path (w : Trunk X n u m) (lo : n≤x) (hi : x≤X.n) :
    Chain X 1 x n := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.eq_or_lt_of_le lo with e|lt
    · rw [e];exact .refl _
    exact .step (ih _ (X.lt (by omega) _) (w.inner lt hi) (Nat.le_trans (X.le _ _) hi))

theorem Live.coil_pre (l : P.Live) (k : Nat) (lo : i<P.n) :
    Pre (P.take i) (P.expand k) := by
  refine ⟨by rw [take_n,l.expand_n];omega,?_⟩
  intro x hx r
  rw [take_n] at hx
  rw [P.take_p (by omega : x≤i),expand_old (by omega : x<P.n)]

end BM.Table
