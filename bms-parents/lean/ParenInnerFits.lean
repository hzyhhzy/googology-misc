import ParenHeadOrder
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Stage.eraseOut (w : Stage Y C G d) (hi : i≤G.root)
    (com : Common X Y) (hr : 0<r) (hp : 0<X.p X.n r) (lt : X.p X.n r<i)
    (o : Ordered (X.erase r) i) (ly : Y.p Y.n r<i)
    (same : ∀ j, j<r → X.p X.n j=Y.p Y.n j) : OutAt X C i r := by
  rw [erase_eq com hr same] at o
  have pos : 0<Y.p Y.n r := by
    by_cases e : Y.p Y.n r=0
    · have low : Y.top<r := w.input.marked.ctrl_le (Nat.le_refl _) hr e
      have eq : Y.erase r=Y := by
        apply (Y.weaken_common r 0).eq
        intro j _
        rcases Nat.lt_or_ge j r with l|l
        · exact Y.weaken_low _ l
        change (Y.erase r).p Y.n j=Y.p Y.n j
        rw [Y.erase_above hr l,top_zero (by omega : Y.top<j)]
      rw [eq] at o
      exact False.elim (w.fail_order hi o)
    omega
  have u := w.force_row hi hr pos ly o
  exact ⟨hr,hp,lt,u.ref,u.right,fun j hj => (same _ hj).trans (u.low _ hj)⟩

theorem Landing.externalOut (z : Landing P x b m u t)
    (w : GateSource P x (P.inheritAt x m b) C G d) (bi : b<i) (hi : i≤G.root)
    (bd : Boundary (P.take x) i) : ∃ r, OutAt (P.take x) C i r := by
  have lo := z.ub
  have ht := z.topX
  rcases bd with ⟨l,e,_⟩|⟨r,hr,hp,lt,o⟩
  · rw [l.root_eq,ht,w.len,P.take_p (Nat.le_refl _),z.edge] at e;omega
  have rm : r≤m := Nat.le_of_not_gt (fun h => Nat.ne_of_gt hp (top_zero (by omega : (P.take x).top<r)))
  have same (j : Nat) (h : j<m) :
      (P.take x).p (P.take x).n j=(P.inheritAt x m b).p (P.inheritAt x m b).n j := by
    rw [w.ny,w.len,P.take_p (Nat.le_refl _),z.lowerCrown.under h]
  refine ⟨r,w.stage.eraseOut hi w.via.common hr hp lt o ?_ (fun _ h => same _ (by omega))⟩
  rcases Nat.eq_or_lt_of_le rm with e|l
  · rw [w.ny,z.lowerCrown.high (by omega : m≤r)]
    exact Nat.lt_of_le_of_lt (P.le _ _) bi
  rw [←same _ l];exact lt

theorem GateInput.fit (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (pos : 0<i) (hi : i≤G.root) (fx : x≤f i) (bd : Boundary (P.take x) i) :
    Fits (P.take x) C i := by
  cases v with
  | plain _ _ => exact w.stage.force hi bd
  | @lower b m u t z _ z' _ _ =>
    have lt : b<i := Nat.lt_of_not_ge fun h => Nat.not_le_of_lt (z.exposed pos h) fx
    exact .inr (z'.externalOut w lt hi bd)

end BM.Table
