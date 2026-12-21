import ParenTreeCopies
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem GateSource.needed (w : GateSource P x Y C G d) (hs : G.top=1)
    (k0 : k=P.trimCount G d) (e : k<d) :
    ∃ y, x<y ∧ y≤P.n ∧ Chain P 1 y (G.root+k*G.w) := by
  have a := w.stage.live.pos
  have n := w.room (k:=k+1) e
  have cut : Wall P (G.root-1) (G.root-1+k*G.w) := by
    by_cases h : k=0
    · rw [h,Nat.zero_mul,Nat.add_zero]
      exact .start P (by have := w.le;omega)
    rw [k0]
    exact of_decide_eq_true (lastHit.hit (by omega : 0<P.trimCount G d))
  have localCut := w.treeWall (k:=k+1) hs e
  apply Classical.byContradiction
  intro no
  have next : Wall P (G.root-1) (G.root-1+(k+1)*G.w) := by
    have wp := w.stage.live.wpos
    have le := w.le
    refine ⟨by omega,by omega,?_⟩
    intro y hy yn lo
    by_cases old : y≤x
    · rw [←P.take_p old]
      exact localCut.edge hy (by rw [w.len];exact old) (by rw [P.take_p old];exact lo)
    have v := w.room (Nat.le_of_lt e)
    by_cases use : G.root+k*G.w≤P.p y 1
    · exact False.elim (no ⟨y,by omega,yn,.step (w.treePath e use (by omega))⟩)
    exact cut.edge (by omega) yn (by omega)
  have g : k+1≤P.trimCount G d := lastHit.maximal (Nat.succ_pos _) e (decide_eq_true next)
  omega

theorem GateSource.noTrim (w : GateSource P x Y C G d)
    (hs : G.top=1) (no : P.trimCount G d=0) :
    ∃ y, x<y ∧ y≤P.n ∧ Chain P 1 y G.root := by
  simpa only [Nat.zero_mul,Nat.add_zero] using w.needed hs no.symm w.stage.pos

theorem Journey.limit (w : Journey P x Y Z C G d f) (v : Tended P f) : f G.root≤x := by
  by_cases h : x≤f G.root
  · exact Nat.le_of_eq (w.inside v h).1
  omega

theorem Pruning.clean (w : Pruning P x Y Z C G d k f) (v : Tended P f)
    (h : k<d ∨ f G.root<x) : ClearAt f (G.root-1+k*G.w) := by
  apply v.clear w.wall
  intro b
  have a := w.stage.live.pos
  have n := Nat.le_trans (w.room w.boundK) w.le
  have e := v.mono b (by omega : G.root-1≤G.root) (by omega)
  have fx := w.limit v
  rcases Nat.eq_or_lt_of_le w.boundK with eq|lt
  · have := h.resolve_left (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))
    have m := v.soon a w.stage.lt w.le this w.toCopy
    rw [eq];omega
  obtain ⟨y,xy,yn,c⟩ := w.needed w.row w.count lt
  have l := Nat.mul_pos w.posK w.stage.live.wpos
  have := v.soon a (by omega : G.root<G.root+k*G.w) yn (by omega) c
  omega

end BM.Table
