import ParenReel
/-!
The shorter return has exactly the same low paths and
the same suffix at the anchor. Its lift strictly exceeds the
generator and supplies a descent to the generator.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Bloom.slice (w : Bloom P n t m i) :
    Bloom (P.take i) n t m (P.take i).n := by
  have c := w.crown
  have oi := w.lo
  have it := c.lt
  rw [c.nt]
  have d := Nat.le_of_eq c.nt.symm
  refine ⟨⟨w.toFair.pre (P.take_pre _) (by omega),w.high,w.height,oi,d,
    w.path.cut (P.take_pre _) d,?_⟩,?_⟩
  · intro s hs
    rw [P.take_p (Nat.le_refl _),P.take_p (by omega : t≤i),w.tie _ hs]
  rw [P.take_p (Nat.le_refl _)]
  exact w.near.cut (P.take_pre _) (Nat.le_trans (P.le _ _) d)

theorem Bloom.sliced_cap (w : Bloom P n t m i) :
    (P.take i).capAt (P.take i).n m t=P.capAt i m t := by
  rw [w.crown.nt,capAt,take_take,Nat.min_self];rfl

namespace Reel
theorem bloom (w : Reel P G n t m i d) : Bloom P n t m i := by
  have it := Nat.lt_of_lt_of_le w.ti w.next
  have a := w.beforeI
  have il : i≤(P.take i).n := by rw [take_n];omega
  have c := w.path
  have p := w.near
  have z := w.last (Nat.le_refl _)
  rw [z] at p
  have y := (w.slide.pull_path (Nat.le_trans ((P.take i).le _ _) il)
    (by rw [move_lt w.ti];exact p :
      Chain P m (move G.root (d*G.w) ((P.take i).p i (m-1))) (move G.root (d*G.w) t)))
  rw [P.take_p (Nat.le_refl _)] at y
  refine ⟨⟨w.toFair,w.high,w.height,w.ni,Nat.le_of_lt a,?_,?_⟩,
    y.pre (P.take_pre _) (Nat.le_trans (P.le _ _) il)⟩
  · have e := w.slide.pull_path il (by
      rw [move_ge w.next,move_lt w.ti,←w.offset];exact c :
        Chain P (m-1) (move G.root (d*G.w) i) (move G.root (d*G.w) t))
    exact e.pre (P.take_pre _) il
  intro j hj
  have eq := w.last (Nat.le_of_lt hj)
  rw [P.take_p (Nat.le_refl _),w.tie _ hj] at eq
  exact (move_eq_iff (u := G.root) (d := d*G.w)).mp
    (by rw [move_lt (Nat.lt_trans (P.lt w.pos j) w.ti)];exact eq.symm)

theorem strict (w : Reel P G n t m i d) : Diff G (P.capAt i m t) i m := by
  have c := w.bloom.crown
  refine ⟨by have := c.lt;omega,Nat.le_of_lt w.short,Nat.le_of_eq c.n.symm,?_,?_,?_⟩
  · intro y hy r;rw [c.prior hy,w.old (Nat.lt_trans hy w.short)]
  · intro r hr;rw [c.beforeRow hr,w.old w.short]
  rw [c.hit,←w.old w.short,w.bloom.cell];exact P.lt w.pos _

theorem descend (w : Reel P G n t m i d) :
    Via n t m (P.capAt i m t) G := by
  apply w.bloom.band.reaches w.log.fair w.strict.lex.asymm
  exact (w.strict.cutEq (by have := w.ni;have := w.before;omega)).symm

theorem projection (w : Reel P G n t m i d) :
    Slide (P.capAt i m t) (P.capAt P.n m t) G.root (d*G.w) G.top := by
  have c := w.bloom.crown
  have f := w.crown
  have g := w.next
  have le := w.beforeI
  have b := w.offset
  refine ⟨w.live.pos,by rw [c.n];omega,by rw [f.n,c.n];exact b,?_,?_,?_,?_⟩
  · intro j r hr
    rw [f.prior (by omega : j < P.n)]
    by_cases l : j<i
    · rw [c.prior l]
    have a : r<m := by have := w.lastHead (by omega);omega
    rw [c.underCap (by omega) a]
  · intro r hr
    rcases Nat.eq_or_lt_of_le g with eq|lt
    · subst i
      rw [←b]
      rcases Nat.lt_trichotomy r m with u|u|u
      · rw [c.beforeRow u,f.beforeRow u,b,w.slide.high hr,P.take_p (Nat.le_refl _)]
      · rw [u,f.hit,c.hit]
      rw [f.above u,c.above u]
    rw [c.prior lt,f.prior (by omega : G.root+d*G.w<P.n),w.slide.high hr,
      P.take_p g]
  · intro r hr
    have q := w.slide.low hr
    apply q.same
    intro j _ hj
    rcases Nat.eq_or_lt_of_le (by omega : j≤P.n) with eq|lt
    · exact f.underCap (by omega) (Nat.lt_trans hr (w.lastHead (by omega)))
    exact f.prior lt _
  intro j hj hu r
  rw [c.n] at hu
  rcases Nat.eq_or_lt_of_le hu with eq|lt
  · subst j
    rw [←b]
    rcases Nat.lt_trichotomy r m with u|u|u
    · rw [c.beforeRow u,f.beforeRow u,b,w.slide.copy hj (by rw [take_n];omega),
        P.take_p (Nat.le_refl _)]
    · rw [u,c.hit,f.hit,move_lt w.ti]
    rw [c.above u,f.above u,move_lt w.live.pos]
  rw [c.prior lt,f.prior (by omega : j+d*G.w<P.n),w.slide.copy hj
    (by rw [take_n];omega),P.take_p hu]

end Reel
end BM.Table
