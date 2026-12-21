import ParenFrozenMove
/-!
Preservation of the selected comparisons under a roll.
The rival test in the frozen prefix ends at column n-1.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Fair.unfolded (o : Fair P n t m) (hl : P.Live) (z : Pre Q (P.expand k))
    (cap : Q.n+t < n+n) (hn : n ≤ y)
    (ok : Inspect n t m r x y) (e : Q.Pair r x y) : Q.InOrder r x y := by
  have f := e.pre z
  have applyPre : (P.expand k).InOrder r x y → Q.InOrder r x y :=
    fun d => d.pre z (Nat.le_of_lt e.lt) e.le
  by_cases hy : y < P.n
  · apply applyPre
    have d : P.Aligned x y 0 k := ⟨hl,e.lt,hy,Nat.zero_le _,.inr rfl⟩
    simpa using o.ord.aligned (o.order hn ok) d (by simpa using f)
  have root := hl.lt
  obtain ⟨j,b,hj,hb,hb',rfl⟩ := hl.block (by omega : P.root ≤ y) f.le
  have pos : 0 < j := by
    by_cases hz : j=0
    · rw [hz,Nat.zero_mul,Nat.add_zero] at hy;omega
    omega
  by_cases hx : x < P.root
  · have al : P.Aligned x b j k := ⟨hl,by omega,hb',hj,.inl hb⟩
    rcases Nat.lt_or_ge P.root n with out|inside
    · rw [← move_lt hx (j*P.w)] at e ⊢
      exact o.frozenAligned z cap al out pos e
    have prev : Inspect n t m r x b := by unfold Inspect at ok ⊢;omega
    apply applyPre
    rw [← move_lt hx (j*P.w)] at f ⊢
    exact o.ord.aligned (o.order (by omega : n≤b) prev) al f
  have hxy := f.lt
  obtain ⟨i,a,_,ha,ha',rfl⟩ := hl.block (by omega : P.root ≤ x)
    (Nat.le_trans (Nat.le_of_lt hxy) f.le)
  have ie := hl.index_le ha hb' (Nat.le_of_lt hxy)
  rcases Nat.lt_or_ge P.root n with out|inside
  · rcases Nat.eq_or_lt_of_le ie with eq|lt
    · subst j
      rw [← move_ge ha] at e ⊢
      exact o.frozenAligned z cap ⟨hl,by omega,hb',hj,.inl hb⟩ out pos e
    have cut := o.root_le hl out
    have eq : i=0 := by
      by_cases e0 : 0 < i
      · have high := Nat.mul_le_mul_right P.w (show 1+1 ≤ j by omega)
        rw [Nat.succ_mul,Nat.one_mul] at high
        have := hl.root_w
        have := o.start
        have := e.le
        omega
      omega
    rcases Nat.eq_or_lt_of_le ha with g|g
    · subst a
      rw [eq,Nat.zero_mul,Nat.add_zero] at e ⊢
      exact o.frozenHead z cap hl out hj pos hb hb' e
    have seam : Inspect n t m r a P.n := by
      rw [eq,Nat.zero_mul,Nat.add_zero] at ok
      unfold Inspect at ok ⊢;omega
    exact applyPre (o.ord.cross (o.order o.start seam) hl lt hj g ha' hb hb' f)
  apply applyPre
  have prev : Inspect n t m r a b := .inr (.inl (by omega))
  have g := o.order (by omega : n≤b) prev
  rcases Nat.eq_or_lt_of_le ie with eq|lt
  · subst j
    rw [← move_ge ha] at f ⊢
    exact o.ord.aligned g ⟨hl,by omega,hb',hj,.inl hb⟩ f
  rcases Nat.eq_or_lt_of_le ha with eq|ha
  · subst a
    exact o.ord.head_later g hl lt hj hb hb' f
  exact o.ord.cross (o.order o.start (.inr (.inl (by omega : n≤a)))) hl lt hj ha ha' hb hb' f

theorem Fair.roll (w : Fair P n t m) (l : P.Live) (high : n ≤ P.root ∨ 1 < P.top)
    (hx : P.n ≤ x) (cap : x+t < n+n) : Fair (P.roll x) n t m := by
  refine ⟨w.toBand.roll l high hx cap,?_,?_⟩
  · have g := w.start
    have := w.before
    have d := l.roll_diff hx
    have h : (P.roll x).take (n-1)=P.take (n-1) :=
      take_same _ (by rw [l.roll_n];omega) (by omega) (fun _ hi => d.cols _ (by omega))
    rw [h];exact w.frozen
  exact fun _ _ _ hb ok e =>
    w.unfolded l ((P.expand x).take_pre x) (by rw [l.roll_n];omega) hb ok e

end BM.Table
