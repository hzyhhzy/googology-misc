import ParenRenovate
/-!
The stored occurrence of the term may be farther to the
right than the end of A, and its low edges can be paths.
This is enough to insert the compressed occurrence.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Depot (T A B : Table h) (a b m d : Nat) : Prop where
  pre : Pre A B
  late : A.n<a+d
  slide : Slide T B a d m
  low : ∀ ⦃r⦄, 0<r → r<m → Chain B r (a+d) b

theorem Cabin.inside (w : Cabin P A Y a b m) (z : Depot P A B a b m d) :
    ∃ g, Emb Y B g ∧ ∀ i, i≤A.n → g i=i := by
  have l := z.late
  have c := w.ab
  have u := w.bh
  have n := w.slide.len
  have p := w.slide.le
  let F := fun i => if i=A.n+1 then a+d else i
  have bg : Emb (Y.take (A.n+1)) B F := by
    refine Emb.addTip (f:=id) (by omega) (by omega) ?_ ?_ z.slide.rebase.target ?_
    · rw [Nat.add_sub_cancel,w.pre.take_eq];exact .initial z.pre
    · simp only [id,Nat.add_sub_cancel];omega
    intro r hr
    change Chain B r (a+d) (Y.p (A.n+1) r)
    by_cases h : r<m
    · rw [w.pivot hr h];exact z.low hr h
    have e := w.slide.high (by omega : m≤r)
    rw [Nat.add_sub_of_le (by omega : a≤A.n+1)] at e
    rw [e,←z.slide.high (by omega : m≤r)]
    exact .one _ _ _
  have eq : a+(A.n+1-a)=A.n+1 := by omega
  rw [←eq] at bg
  refine ⟨_,w.slide.rebase.combine bg z.slide.emb ?_ ?_,?_⟩
  · intro x hx
    rcases Nat.eq_or_lt_of_le hx with rfl|h
    · rw [move_self,eq,move_self];exact if_pos rfl
    rw [move_lt h,move_lt h];exact if_neg (by omega)
  · intro _;rw [eq,move_ge (by omega : a≤a+1)];unfold F;rw [if_pos rfl];omega
  intro i hi
  rw [combo_old (by omega : i≤a+(A.n+1-a))]
  exact if_neg (by omega)

variable [R : Rank h]

theorem Cabin.recover (w : Cabin P Q X a b m) (z : Cabin P A Y a b m)
    (e : Renovate Q A b m) (dpt : Depot P A B a b m d)
    (v : Pre X U) (l : Pre B V) (mu : U.Marked) (mv : V.Marked)
    (sl : Hinge U V b m X.n B.n) : U ≼ʳ V := by
  have y : Pre A V := dpt.pre.trans l
  have g : Hinge V (V.stitch Y B.n) b m B.n Y.n :=
    sl.flip.detached.hinge (Nat.le_trans z.bh z.pre.le) (by
      intro i r hi
      rw [←z.pre.eq (Nat.le_trans hi.le z.bh),y.eq (Nat.le_trans hi.le z.bh)])
  have gy := V.stitch_pre Y B.n
  have zy := z.pre.trans gy
  have mz : (V.stitch Y B.n).Marked := by
    apply g.flip.prolong _ mv gy rfl z.mark
    rw [←zy.eq z.bh,←y.eq z.bh];exact .refl _
  have q := (sl.trans g).close (w.paired z e) v gy
  apply Weak.trans (e.rank (w.pre.trans v) zy q mu mz)
  obtain ⟨f,r,fix⟩ := z.inside dpt
  exact (g.flip.emb (f:=f) (by rw [gy.take_eq,l.take_eq];exact r)
    (fun i hi => fix i (Nat.le_trans hi z.bh))).rank mv

end BM.Table
