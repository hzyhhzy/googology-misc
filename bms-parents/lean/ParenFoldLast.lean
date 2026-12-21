import ParenFoldCover
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Live.coilRow (l : Q.Live) (hi : Q.root<i) (hn : i≤Q.n) (lo : i=Q.n → r<Q.top) :
    (Q.coil 1).p (i+Q.w) r=move Q.root Q.w (Q.p i r) := by
  rcases Nat.eq_or_lt_of_le hn with eq|lt
  · subst i
    have e := l.coil_last 1 (lo rfl)
    rw [l.coilOne,Nat.one_mul] at e;exact e
  rw [l.coilPrior (by omega : i+Q.w<Q.n+Q.w),l.turn_copy hi hn]

theorem Receipt.exact [R : Rank h] (b : Receipt Q a m q z) (w : Fold P a m q p f)
    (slot : Slot P Q q h p q) (mq : Q.Marked) (e : Q.n=q+z) (top : Q.top=m) :
    P ≼ʳ Q := by
  have l : Q.Live := by unfold Live;rw [top];exact b.row
  have root : Q.root=a := by rw [l.root_eq,top,e,b.use]
  rw [←root,←top] at w b
  have z0 := b.gap
  obtain ⟨F,c,old,mx⟩ := w.cover slot (by omega) l mq
  let G := fun i => if i≤p then F i else q+(i-p)+Q.w
  have L := slot.size
  have A := b.left
  have pp : (P.take p).n=p := Nat.min_eq_left slot.le
  have base : ∀ ⦃i⦄, i≤p → G i=F i := fun _ h => if_pos h
  have up : ∀ ⦃i⦄, 0<i → G (p+i)=q+i+Q.w := by
    intro i hi;unfold G;rw [if_neg (by omega),Nat.add_sub_cancel_left]
  have fin : G P.n=(Q.coil 1).n := by rw [show P.n=p+z by omega,up z0,l.coilOne];omega
  have before : ∀ ⦃i⦄, i≤q → G i=i := by
    intro i hi;rw [base (Nat.le_trans hi w.right),old _ hi]
  apply Weak.trans _ (l.coil_eq 1).1
  suffices t : Emb P (Q.coil 1) G from t.rank (l.coil_mark mq 1)
  refine ⟨before (by omega),Nat.le_of_eq fin,?_,?_⟩
  · intro i j ij _
    by_cases a : j≤p
    · rw [base a,base (by omega : i≤p)];exact c.mono ij (by omega)
    by_cases a : i≤p
    · rw [base a]
      have y := c.weak a (by omega : p≤(P.take p).n)
      unfold G;rw [if_neg (by omega : ¬j≤p)];omega
    unfold G;rw [if_neg a,if_neg (by omega : ¬j≤p)];omega
  intro i hi r hr
  by_cases h : i≤p
  · rw [base h,base (Nat.le_trans (P.le _ _) h),←P.take_p h]
    exact c.edge (by omega) r hr
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤i)
  have hx : 0<x := by omega
  have xq : q+x≤Q.n := by omega
  have link := slot.tail hx xq r hr
  by_cases lo : q+x=Q.n → r<Q.top
  · rw [up hx]
    apply Chain.step
    rw [l.coilRow (by omega : Q.root<q+x) xq lo]
    rcases link with ⟨eq,s⟩|⟨i,h,e1,e2⟩
    · rw [before s.le,eq]
      apply l.coilLow mq
      rcases Nat.eq_or_lt_of_le xq with endAt|lt
      · exact .of_le (b.low hr (lo endAt) (by rw [←show x=z by omega,←eq];exact s.le)
          |> fun t => by rw [show x=z by omega];exact t) (by have := lo endAt;omega)
      exact b.free (by omega) (by omega) hr (by rw [←eq];exact s.le)
    rw [e1,e2,move_ge (by omega : Q.root≤q+i),up h];exact .refl _
  have ix : p+x=P.n := by omega
  have tp := slot.top (by omega : q<Q.n)
  have lp := slot.live (by omega : q<Q.n) l
  rw [ix,fin]
  rcases Nat.eq_or_lt_of_le (by omega : Q.top≤r) with eq|lt
  · rw [←eq,←tp,←lp.root_eq,tp,slot.outer (by omega) l mq A |>.rootsEq,before A]
    have y := (l.coil_live 1).root_eq
    rw [l.coil_top,l.coil_root] at y
    rw [y];exact .one _ _ _
  rw [top_zero (by omega : P.top<r),before (by omega)]
  exact .zero _ _ _

end BM.Table
