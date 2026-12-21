import ParenViewOut
/-!
A closed projection restores the original table by one
of the two existing block comparisons. The body case uses the
descent supplied by a marked source.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

theorem Projection.offer [R : Rank h] (w : Projection Z U C G d) (n : U.n=G.root) :
    Offer U G G.top G.n := by
  have len := w.live.lt
  apply w.fresh.offer w.std (by omega)
  · rcases w.above with e|lt
    · rw [e] at n;omega
    have f := lt.difference (by omega)
    exact (f.leftPre (G.take_pre _)
      (by rw [take_n];have := f.right;omega)).lex
  rw [n]
  have c := w.common
  rw [take_all U (Nat.le_of_eq n)] at c
  exact c

theorem Projection.headSupply [R : Rank h] (w : Projection Z U C G d) (n : U.n=G.root) :
    HeadSupply U G := by
  have c := w.common
  rw [take_all U (Nat.le_of_eq n)] at c
  refine ⟨w.fresh,w.std.marked,w.live,n,c,U,G,G.n,id,w.fresh,w.offer n,.id _ _,?_,?_⟩
  · rw [n];exact Rebase.id _ (Nat.le_of_lt w.live.lt)
  rw [n];exact .id _ _

theorem Exterior.head [R : Rank h] (w : Exterior Z C G d r) (e : C.n = G.root+d*G.w) :
    Head Z (Z.quotient G d) G d := by
  have n := w.slide.len
  have endZ := w.n.trans e
  have len : (Z.quotient G d).n = G.root := by omega
  refine ⟨w.view.headSupply len,w.mark,w.pos,endZ,fun _ hi => w.view.prev hi,?_,?_⟩
  · intro i hi
    rw [w.out.low _ (Nat.lt_trans hi (w.prevRow e)),(w.base.through e).2 _ (Nat.le_of_lt hi),
      w.column e,endZ]
  intro i hi
  rw [len,endZ,w.slide.high hi]

theorem Exterior.reserve (w : Exterior Z C G d r) (body : G.root+d*G.w < C.n)
    (lt : G ≺ₗ Z.quotient G d) :
    ∃ t, G.root ≤ t ∧ Reserve (Z.quotient G d) G t := by
  let U := Z.quotient G d
  let V := C.quotient G d
  have len : U.n=V.n := w.view.pastQ.len
  have h : G.root < (C.quotient G d).n := by rw [w.base.body body];exact (w.base.deck body).past
  have p := w.projected
  have high : 1 < r := by
    have q := (w.base.deck body).first
    by_cases eq : r=1
    · have f := w.out.right;rw [eq] at f;omega
    have := w.out.row;omega
  have first := p.low 1 high
  have h1 : 1 < U.top := by
    by_cases e : U.top < r
    · exact False.elim (Nat.ne_of_gt p.src (top_zero e))
    omega
  have c : Chain U 1 U.n G.root := by
    have z := w.base.returns
    change Chain V 1 V.n G.root at z
    rw [←len] at z
    apply z.same
    intro i _ hi
    rcases Nat.eq_or_lt_of_le hi with e|l
    · subst i
      change U.p U.n 1 = V.p U.n 1
      change U.p U.n 1 = V.p V.n 1 at first
      rwa [←len] at first
    exact w.view.pastQ.past l _
  change G.root < V.n at h
  have b := c.branch (by omega)
  have hb := b.gt
  have pl := b.path.le
  have pn : U.n ≤ G.n := w.view.extent.2.1
  refine ⟨_,Nat.le_sub_one_of_lt hb,b.twig,.inr h1,U,G,_,id,Rebase.id _ (by omega),
    Rebase.id _ (by omega),?_,w.view.fresh,fun inst => w.view.fresh.go (R := inst) w.std lt⟩
  apply take_same _ (by omega) (by omega)
  intro i hi r;exact w.view.leading (by omega : i < U.n) _

theorem Exterior.cycle (w : Exterior Z C G d r) (body : G.root+d*G.w < C.n) :
    Cycle Z (Z.quotient G d) G d := by
  have start : G.root < (Z.quotient G d).n := by
    rw [w.view.pastQ.len,w.base.body body];exact (w.base.deck body).past
  have b := w.slide
  have u := w.view
  refine ⟨w.mark,u.fresh,w.std.marked,w.live,u.liveQ,start,u.extent.2.1,b.len,
    fun _ hi => u.leading hi,fun _ hi => u.prev hi,b.top start,?_,
    .inr ⟨Nat.le_of_lt w.under,fun eq => False.elim (Nat.ne_of_lt w.under eq),?_⟩,
    u.above.imp_right (w.reserve body)⟩
  · intro i _
    rw [b.len,b.copy start (Nat.le_refl _)]
  rw [b.root u.liveQ start,move_lt w.under]

end BM.Table
