import ParenRoom
/-!
Coordinates of an unfinished relative contraction. Move the
last column back by d whole blocks. This includes control one.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def laps (P G : Table h) := (P.n-G.root)/G.w

def rewind (P G : Table h) := P.n-P.laps G * G.w

structure Reel (P G : Table h) (n t m i d : Nat) : Prop extends Recall P G n t m where
  internal : n≤G.root
  next : G.root≤i
  short : i<G.n
  offset : P.n=i+d*G.w
  positive : 0<d

theorem Recall.reel (w : Recall P G n t m) (ne : P.capAt P.n m t≠G) :
    Reel P G n t m (P.rewind G) (P.laps G) := by
  have hi := w.end_or_inside.resolve_left ne
  have a := w.len
  have b := w.live.wpos
  have g := w.live.root_w
  have e := Nat.mod_add_div (P.n-G.root) G.w
  rw [Nat.mul_comm] at e
  have h := Nat.mod_lt (P.n-G.root) b
  unfold rewind laps
  exact ⟨w,hi,by omega,by omega,by omega,Nat.div_pos (by omega) b⟩

namespace Reel
theorem ni (w : Reel P G n t m i d) : n≤i := Nat.le_trans w.internal w.next
theorem beforeI (w : Reel P G n t m i d) : i<P.n := by
  have := Nat.mul_pos w.positive w.live.wpos
  have := w.offset;omega

theorem ti (w : Reel P G n t m i d) : t<G.root := Nat.lt_of_lt_of_le w.before w.internal

theorem turns (w : Reel P G n t m i d) : d≤P.n := by
  have f := Nat.mul_le_mul_left d w.live.wpos
  rw [Nat.mul_one] at f;have := w.offset;omega

theorem toPump (w : Reel P G n t m i d) : Pre P (G.pump d) := by
  have l := w.live
  have h := w.offset
  have s := w.short
  have ex : Pre P (G.expand d) := w.log.pre.pull (G.expand_pre w.turns)
    (by rw [l.expand_n];omega)
  rw [l.expand] at ex
  exact ex.trans ((G.pump d).take_pre _)

theorem slide (w : Reel P G n t m i d) : Slide (P.take i) P G.root (d*G.w) G.top := by
  have f := w.toPump
  have h := w.offset
  have hn := w.next
  have hs := w.short
  have d0 := w.live.slide_pump w.log.fair.mp d
  refine ⟨w.live.pos,by rw [take_n];omega,by rw [take_n];omega,?_,?_,?_,?_⟩
  · intro j r e;exact (P.take_p (by omega : j≤i) r).symm
  · intro r hr;rw [P.take_p hn,w.old w.live.lt,f.eq (by omega),d0.high hr]
  · intro r hr;exact (d0.low hr).cut f (by omega)
  intro j hj hi r
  rw [take_n] at hi
  rw [P.take_p (by omega : j≤i),w.old (by omega : j<G.n),f.eq (by omega),
    d0.copy hj (by omega)]

theorem lastHead (w : Reel P G n t m i d) (e : i=G.root) : G.top<m := by
  subst i
  have f := w.ti
  have s := w.slide
  have a := w.offset
  have c := w.cell
  have ht := P.lt w.pos m
  apply Nat.lt_of_not_ge
  intro h
  have l := s.low (by have := w.high;omega : m-1<G.top)
  rw [←a] at l
  rcases Nat.eq_or_lt_of_le h with eq|gt
  · have d := s.high (Nat.le_of_eq eq.symm)
    rw [←a,P.take_p (Nat.le_refl _)] at d
    have := w.clear w.beforeI l w.ti
    omega
  have b := s.low gt
  rw [←a] at b
  have := (b.next (Nat.ne_of_gt w.beforeI)).le
  omega

theorem last (w : Reel P G n t m i d) (hr : m-1 ≤ r) :
    P.p P.n r=move G.root (d*G.w) ((P.take i).p i r) := by
  rw [w.offset]
  rcases Nat.eq_or_lt_of_le w.next with e|lt
  · subst i
    rw [w.slide.high (by have := w.lastHead rfl;omega : G.top≤r),move_lt
      ((P.take G.root).lt w.live.pos _)]
  exact w.slide.copy lt (by rw [take_n];have := w.beforeI;omega) _

end Reel
end BM.Table
