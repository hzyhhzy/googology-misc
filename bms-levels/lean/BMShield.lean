import BMSplitTree
/-! When a retained continuation has a high direct reference, the fast
pass uses the actual terminal column and first performs a separation. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure Shield (P A X C G : Table h) (d x : Nat) : Prop extends Action P X X C G d where
  cutA : Split P A G.root G.top x
  violation : ¬P.Capped G.root G.top (P.retain X X G d)

theorem Action.shield (w : Action P X X C G d)
    (e : ¬P.Capped G.root G.top (P.retain X X G d)) :
    Shield P (P.separate G.root G.top (P.splitEnd G.root G.top))
      X C G d (P.splitEnd G.root G.top) := by
  refine ⟨w,(Divider.find w.original w.live.pos w.live ?_).run,e⟩
  by_cases big : G.top+1 ≤ P.incoming G.root
  · exact big
  exfalso
  apply e
  intro i r _ _ hr eq
  have := incoming_hi w.live.pos (by omega) eq;omega

namespace Shield

theorem beyond (w : Shield P A X C G d x) : P.retain X X G d < x := by
  by_cases hi : P.retain X X G d < x
  · exact hi
  exfalso
  apply w.violation
  intro i r he _ hr
  exact w.cutA.late (by omega) hr

theorem bound (w : Shield P A X C G d x) : X.n ≤ x := by
  have h := w.beyond
  by_cases act : P.Active X X G d
  · rw [retain,if_pos act] at h
    exact Nat.le_of_not_gt fun lt =>
      w.cutA.stop lt w.beginX.le w.cut.gt (by omega) w.cut.path
  rw [retain,if_neg act] at h
  omega

theorem terminal (w : Shield P A X C G d x) (eq : X.n = x) :
    G.root+d*G.w < C.n ∧ X.Slips G.root (G.root+d*G.w) G.top := by
  have h := w.beyond
  have act : P.Active X X G d := by
    by_cases e : P.Active X X G d
    · exact e
    rw [retain,if_neg e] at h;omega
  rcases act with e|e|⟨lt,hi⟩
  · contradiction
  · rw [←w.n];exact e
  have c := w.cut.cont w.original lt hi
  have z := w.cut.path.le
  exact False.elim (w.cutA.stop (by omega) lt w.cut.gt (by omega) c)

theorem pad (w : Shield P A X C G d x) :
    Pad A (X.quotient G d) G.root G.top G.root := by
  have e := w.cutA
  have len := e.len
  have start := w.anchor
  have bound := w.bound
  have high := e.le
  have twig := e.branch start bound
  have n : (A.take (X.n+1)).n = X.n+1 := by rw [take_n];omega
  rcases Nat.eq_or_lt_of_le bound with eq|lt
  · obtain ⟨ebody,slip⟩ := w.terminal eq
    obtain ⟨y,qy,ht⟩ := w.toStage.slip ebody slip
    subst x
    have c := e.twin
    rw [w.beginX.take_eq] at c
    have hq : 1 < (A.take (X.n+1)).top := by rw [c.tops];exact ht
    have l := c.live w.active
    have ne : A.take (X.n+1) ≠ (A.take (X.n+1)).lower := Ne.symm l.lower_diff.lex.ne
    rw [qy]
    refine ⟨_,_,_,A.take_pre _,Fall.lower l,twig,twig.lower hq,?_,
      fun no => False.elim (ne no),y.image.clone (c.lower_clone w.active)⟩
    exact (lower_old (by omega : G.root+1 < (A.take (X.n+1)).n) _).symm
  have c := e.early start lt
  rw [w.beginX.take_eq] at c
  exact ⟨_,_,_,A.take_pre _,Fall.refl _,twig,twig,rfl,fun _ =>
    ⟨by omega,e.enters (by omega) (by omega)⟩,w.toStage.image.clone c⟩

end Shield
end BM.Table
