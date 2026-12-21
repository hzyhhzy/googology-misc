import ParenPullRoll
/-!
Transport the whole relative descent. No equality of ranks
between the original table and its retargeted version is assumed.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Via.repin [R : Rank h] (v : Via n t m P Q) (ht : 0<t) (hu : u<n)
    (le : u ≤ Q.n) (route : Chain Q m u t) :
    u ≤ P.n ∧ Chain P m u t ∧ Desc (P.repin n t u) (Q.repin n t u) := by
  induction v with
  | crop e => exact ⟨Nat.le_trans le e.le,route.pre e le,(e.repin ht hu).desc⟩
  | @turn P x w l _ len cap =>
    have a := w.start
    have d := l.roll_diff len
    have c : Chain P m u t := route.same fun _ _ h => (d.cols _ (by omega) _).symm
    have z : Target P n t m u := ⟨w,hu,c⟩
    have b := z.turnBack l
    refine ⟨by omega,c,?_⟩
    rw [←b.roll cap]
    exact (z.unpin l).desc.trans (b.fresh.roll_desc _)
  | trans _ _ p q =>
    obtain ⟨l,c,g⟩ := q le route
    obtain ⟨h,d,f⟩ := p l c
    exact ⟨h,d,f.trans g⟩

theorem Target.reaches [R : Rank h] (p : Band P n t m) (q : Fair Q n t m)
    (z : Target Q n t m u) (big : ¬P ≺ₗ Q) (fix : P.take (n-1)=Q.take (n-1)) :
    Desc (P.repin n t u) (Q.repin n t u) :=
  ((p.reaches q big fix).repin p.pos z.lt
    (Nat.le_trans (Nat.le_of_lt z.lt) q.start) z.route).2.2

theorem Target.pre (w : Target P n t m u) (v : Pre Q P) (hn : n ≤ Q.n) :
    Target Q n t m u :=
  ⟨w.toBand.pre v hn,w.lt,w.route.cut v (Nat.le_trans (Nat.le_of_lt w.lt) hn)⟩

theorem Target.same (w : Target P n t m u) (v : Band Q n t m)
    (fix : P.take (n-1)=Q.take (n-1)) : Target Q n t m u :=
  ⟨v,w.lt,w.route.same fun _ _ hi => (common_initial fix (by have := w.lt;omega) _).symm⟩

theorem repin_past (P : Table h) (ht : 0<t) (hu : u<n) (e : P.p i r=Q.p i r) :
    (P.repin n t u).p i r=(Q.repin n t u).p i r := by
  by_cases zero : r=0
  · rw [zero,base,base]
  rcases Nat.lt_or_ge i n with a|a
  · rw [P.repin_old _ _ a,Q.repin_old _ _ a,e]
  rw [P.repin_new ht hu a (by omega),Q.repin_new ht hu a (by omega),e]

theorem Band.repin_diff (w : Band P n t m) (v : Band Q n t m)
    (le : t ≤ u) (lt : u<n) (d : Diff P Q i r) :
    Diff (P.repin n t u) (Q.repin n t u) i r := by
  refine ⟨d.pos,d.left,d.right,fun _ hi _ => repin_past _ w.pos lt (d.cols _ hi _),
    fun _ hi => repin_past _ w.pos lt (d.rows _ hi),?_⟩
  rcases Nat.lt_or_ge i n with a|a
  · rw [P.repin_old _ _ a,Q.repin_old _ _ a];exact d.lt
  rw [P.repin_new w.pos lt a d.rpos,Q.repin_new w.pos lt a d.rpos]
  have high : Q.p i r < n → Q.p i r ≤ t := fun h => (v.outer a d.right d.rpos h).le
  have := d.lt
  unfold redirect;split <;> split <;> omega

end BM.Table
