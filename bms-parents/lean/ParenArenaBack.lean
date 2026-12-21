import ParenArenaSupply
/-!
Work backwards through the stations. Each strict bound
allows a new expansion index to be chosen independently.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Ballot.real_head (w : Ballot P X m t u) (big : ¬ X ≺ₗ P.single m t)
    (hr : 0<r) (rh : r≤m) : (X.repin P.n t u).p P.n r=u := by
  rw [X.repin_new w.pos w.length (Nat.le_refl _) hr,w.equal_head big hr rh,
    redirect,if_pos rfl]

variable [R : Rank h]
theorem Arena.step (w : Arena P Q X U m t u k f) (l : Piece P m t u i j d y z s)
    (big : ¬ X ≺ₗ P.reduced m t d z s) (v : Stand Q U V (f u) (f i) m)
    (tgt : Stand Q U Y (f u) (f j) m) (r : Nat) :
    Y.expand r ≺ʳ V := by
  have c := w.trunk
  have y := tgt.expand c.live c.cuts.1 c.cuts.2 r
  have x := v.expand c.live c.cuts.1 c.cuts.2 r
  have st := v.stock w.entry w.ballot.trunk rfl
  have a := w.ballot.trunk.moved st v.mv
  have hi := w.hit l.src
  have h' : ∀ r, 0<r → r≤m → V.p (P.n-1+k+(f i-f u)+1) r=f i :=
    fun _ hr rh => (w.ballot.trunk.movedHead st (w.ballot.real_head w.win hr rh) hr).trans hi
  rw [hi] at a
  obtain ⟨B,d',b⟩ := a.stock w.height h' r
  have p := x.slide
  have e := b.slide
  rw [←Nat.add_sub_of_le v.le] at e
  have t0 : Depot (U.expand r) (V.take (P.n-1+k+(f i-f u))) B
      (f u) (f i) m (f i-f u+d') := by
    refine ⟨b.held.pre,?_,p.compose e,?_⟩
    · rw [take_n];have := b.late;have := v.le;omega
    intro s _ hs
    rw [←Nat.add_assoc,Nat.add_sub_of_le v.le];exact b.slide.low hs
  obtain ⟨H,mh,pr,eg,path,en⟩ := w.setup l.toLeg v
  obtain ⟨Z,tr,rk⟩ := l.gain w.ballot big st b.held
  rw [w.chart.shift (w.gap l.dst l.uj)] at y
  exact (l.upper eg mh (w.mu.expand r) path en t0 tr (w.oldMap l.src) hi
    (w.walk l.toCrossing pr y) (Nat.add_sub_of_le y.le) y.slide).thenWeak rk

theorem Arena.back (w : Arena P Q X U m t u k f)
    (q : Poll P m t u j A) (big : ¬ X ≺ₗ A)
    (v : Stand Q U V (f u) (f j) m) (below : Z ≺ʳ V) : Z ≺ʳ U := by
  induction q generalizing V with
  | unit =>
    have t := v.slide
    rw [Nat.sub_self] at t
    rw [t.still];exact below
  | step q p ih =>
    obtain ⟨V',c⟩ := w.stand p.src
    obtain ⟨r,h⟩ := below.term.2
    exact ih (lex_ge_trans big (larger_left _ _)) c
      (h.thenBelow (w.step p (lex_ge_trans big (larger_right _ _)) c v r))

end BM.Table
