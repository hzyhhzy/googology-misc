import ParenQuietRun
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace FreeSkip
variable (w : FreeSkip P x b m u f)
include w
theorem childWall (endAt : Wall P u x) : Wall P u (P.child u x-1) := by
  have v := w.routeChild
  have y := v.gt
  have l := v.path.le
  have n := endAt.le
  refine ⟨by omega,by omega,?_⟩
  intro j j0 jn h
  rcases Nat.lt_trichotomy j (P.child u x) with t|t|t
  · omega
  · rw [t,v.edge];omega
  by_cases e : x<j
  · exact endAt.edge e jn (by omega)
  have := w.inside (by omega : P.child u x<x) v.path t (by omega)
  omega

theorem later (ht : (P.take x).top=m) (hit : P.p (P.child u x) (m+1)=u)
    (endAt : Wall P b x) : UsesAfter P u b x ∨ ¬Capped P u m x := by
  by_cases y : UsesAfter P u b x
  · exact .inl y
  right;intro h
  have hi := w.row
  have v := w.routeChild
  have vx := v.path.le
  have vu := v.gt
  have l := endAt.noUse (Nat.le_of_lt w.ub) y
  have s : LastSpan P u m (P.child u x-1) x := by
    refine ⟨w.childWall l,l,?_,⟨P.child u x,m+1,by omega,vx,by omega,hit⟩,h⟩
    exact Chain.span (by rw [Nat.sub_add_cancel (by omega : 1≤P.child u x)];exact v.path) w.le
  rw [control_take P w.le] at ht
  have z := (w.watch w.ux (Nat.le_trans (Nat.le_of_lt w.lastCrown.lt) w.le)).ending hi
    (by have := w.uc;omega) s (by omega) (by rw [ht,w.edge]) (by omega)
  have c := z.higher (by omega : P.child u x-1<x) (Nat.le_refl x) hi
    (Nat.le_of_eq w.edge.symm) (by rw [w.edge];exact w.ub) w.bx w.xb
  rw [w.edge] at c
  exact Nat.not_le_of_lt w.low c

theorem strict (ht : (P.take x).top=m) (hit : P.p (P.child u x) (m+1)=u)
    (c : P.Tie (m-1) t b) (walk : RunBack P m u t) : t<u := by
  rcases Nat.eq_or_lt_of_le walk.path.le with e|l
  · subst t
    have high := w.row
    have v := w.routeChild
    have vi := w.childBefore
    have ub := w.ub
    have u0 := w.ux
    have s := (w.watch u0 (Nat.le_trans (Nat.le_of_lt w.lastCrown.lt) w.le)).stem
      w.uc (Nat.le_trans v.path.le w.le) (by omega) hit
    obtain ⟨l,g,b0⟩ := w.zoneAt
    rw [control_take P w.le] at ht
    have p := g.protect (by have := w.uc;omega : f u<b) ub (Nat.le_of_lt w.bx) b0
      (by omega : 0<m) (by rw [ht,w.edge];omega) (by rw [c m (by omega),s.2 (by omega : 0<m) (by omega)];omega)
    exact False.elim (Nat.not_le_of_lt w.low p)
  exact l

theorem returnCase (ht : (P.take x).top=m) (deep : b<P.p x 1) (walk : RunBack P m u t)
    (same : P.inheritAt b m t=P.take b) (std : (P.inheritAt x m b).Standard)
    (wall : Wall P b x) : ReturnCase P x b m u t := by
  have y := w.lands ht deep walk
  have h := w.free
  refine ⟨y,same,std,w.avoids ht walk,wall.detached w.mp ?_,fun _ _ _ => w.roof,?_⟩
  · intro i r hi n
    exact w.gate w.ub w.bx w.xb w.low (by omega : f b<i) n
  intro hit
  exact ⟨w.strict ht hit (y.target.eq.mp same) walk,w.later ht hit wall⟩
end FreeSkip

end BM.Table
