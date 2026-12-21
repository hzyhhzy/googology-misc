import ParenAbsorb
/-!
Closed return with first parent b. The inherited suffix
either already matches or can be installed by the strict
inheritance move before the collapse.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p : Nat} [R : Rank h]

theorem Skip.direct (w : Skip P x b r u) (z : Segment P b x p x)
    (ht : (P.take x).top = r) (cap : Capped P b r p) (eq : P.p x 1=b) :
    Advance P (P.aim b r u x) := by
  have c := w.crown
  have o := w.before w.bx
  have pn := w.oneStep z eq
  have cut := z.right.detached w.mp (s := r) (fun _ _ hi hi' => cap (by omega) hi')
  have e := cut.aimed w.mp w.low w.ub c.row w.hh w.bu w.back
  have pre : Pre (P.capAt b r u) (P.aim b r u x) := P.stitch_pre _ _
  refine ⟨e.mq,e.up.lex,?_,w.shorter e⟩
  rcases c.equal_or_up o w.low with low|lt
  · have f := take_pre_of_le P (by have := w.bx;omega : b ≤ x-1)
    rw [←low] at f
    have strict := (c.live.lower_diff.leftExt f).lex
    apply e.toHinge.collapse w.mp e.mq c.mark c.live c.n c.top pre w.bx low.symm
      (fun _ h l => w.row_same eq h l) (fun _ h => w.upperRow ht h) w.pos
    exact c.mark.go w.st strict x (by rw [take_n];omega)
  have j := c.attach o.ordinary w.low (z.left.detached w.mp cap)
  have a := w.inheritMove z ht (.refl _) w.ux c j lt
  apply a.rank.1.trans
  have ep := e.toHinge
  rw [←pn] at ep
  have d := j.toHinge.over ep
  rw [pn] at d
  have fit := j.pre.take_eq
  rw [c.size] at fit
  have next : ∀ s, 0 < s → (P.stitch (P.inheritAt b r u) p).p (b+1) s = P.p x s := by
    intro s hs
    have q := j.tail (by omega : 0 < 1) (by have := j.size;have := w.le;omega) s (by omega)
    rw [pn] at q
    exact (q.same (by have := P.lt w.pos s;omega)).1.symm
  apply d.collapse j.mq e.mq c.mark c.live c.n c.top pre (Nat.lt_succ_self _) fit
    (fun _ h l => (next _ h).trans (w.row_same eq h l))
    (fun _ h => (next _ (Nat.lt_of_lt_of_le c.row h)).trans (w.upperRow ht h))
    (by omega : 0 < 1)
  rw [show b+1-1=b by omega,fit]
  exact (c.live.lower_pre (by omega : 0 < 1)).desc

end BM.Table
