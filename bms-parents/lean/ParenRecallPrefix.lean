import ParenSlideBuild
/-!
At a station with the same high rows as u, put the copy
of E after that station. Its comparison with the full weak
table follows from the descendant word at u and i.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Route

theorem rival (w : Route P m u u) (y : P.Station m u i) (ui : u<i) : P.Rival u i := by
  have p := w.high
  have h' := w.height
  have eq := w.same y ui
  have f : P.Pair (m-1) u i :=
    ⟨by omega,w.up,ui,y.2.1.le,w.fromU y,(eq _ (by omega)).symm⟩
  exact (w.good.order (Nat.zero_le _) f).next eq

theorem side (w : Route P m u u) (y : P.Station m u i) (ui : u<i)
    (l : Slide P.drop X u (i-u) m) (pre : Pre (P.take i) X) : ¬X ≺ₗ P := by
  have f := w.rival y ui
  have n := y.2.1.le
  have c := w.mp.mono (Nat.le_refl _) y.2.1 (by have := w.high;omega : 1≤m-1)
  have later : ∀ ⦃v⦄, 0<v → i+v≤P.n → ∀ r,
      X.p (i+v) r=move u (i-u) (P.p (u+v) r) := by
    intro v hv lv r
    rw [show i+v=u+v+(i-u) by omega,l.copy (by omega : u<u+v)
      (by rw [drop_n];omega),P.drop_p (by omega : u+v<P.n)]
  intro lt
  have hn := l.len;rw [drop_n] at hn
  obtain ⟨j,r,d⟩ : ∃ j r, Diff X P j r := ⟨_,_,lt.difference (by omega)⟩
  have gt : i<j := by
    apply Nat.lt_of_not_ge;intro h
    have q := pre.eq (by rw [take_n];omega : j≤(P.take i).n) r
    rw [P.take_p h] at q
    exact (Nat.ne_of_lt d.lt) q.symm
  obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt gt)
  subst j
  have bv := d.right
  have hv : 0<v := by omega
  have st : P.Stream i v := .of_chain w.ord bv (w.ord.forest (Nat.le_refl _) c (by omega) bv)
  have mt : P.Match u i v := by
    intro k hk kl s _
    rw [←d.cols _ (by omega : i+k<i+v),later hk (by omega)]
  have q := f _ hv bv st mt r d.rpos (by
    intro s _ sr;rw [←d.rows _ sr,later hv bv])
  rw [←later hv bv] at q
  exact (Nat.not_le_of_lt d.lt) q

variable [R : Rank h]
theorem recover (w : Route P m u u) (y : P.Station m u i) (ui : u<i) :
    ∃ X, Slide P.drop X u (i-u) m ∧ X.take i=P.take i ∧ X.Marked ∧ Desc X P := by
  have q := y.2.1.le
  have v : u≤P.drop.n := by rw [drop_n];omega
  have l : Slide (P.drop.take u) (P.take i) u (i-u) m := by
    apply Slide.from_head v w.up (by rw [take_n];omega)
    · intro j r hj;rw [P.take_p (by omega : j≤i),P.drop_p (by omega : j<P.n)]
    · intro r hr
      rw [Nat.add_sub_of_le (Nat.le_of_lt ui),P.take_p (Nat.le_refl _),
        P.drop_p (by omega : u<P.n),w.same y ui r (by have := w.high;omega)]
    intro r hr
    rw [Nat.add_sub_of_le (Nat.le_of_lt ui)]
    exact (w.mp.mono q (w.fromU y) (by omega : r≤m-1)).cut (P.take_pre _) (by rw [take_n];omega)
  have a := l.append v
  have pre := (P.take i).join_pre P.drop u (move u (i-u))
  have g := pre.take_eq
  rw [take_n,Nat.min_eq_left q] at g
  have mx := a.headAt (w.mp.take _) (by rw [Nat.add_sub_of_le (Nat.le_of_lt ui),g];exact w.mp.take _)
  exact ⟨_,a,g,mx,mx.reaches w.good.standard (w.side y ui a pre)⟩

theorem provision (w : Route P m u u) (y : P.Station m u i) (ui : u<i)
    (left : Emb (P.take i) Q f) (right : Emb P.drop Q g)
    (same : ∀ x, x<u → f x=g x) (hit : g u=f i) : Provision P Q i m f := by
  obtain ⟨X,l,bg,mx,d⟩ := w.recover y ui
  have a := l.rebase
  rw [Nat.add_sub_of_le (Nat.le_of_lt ui)] at a
  refine ⟨w.good.standard,by omega,y.2.1.le,w.row,.inl
    ⟨X,combo u i f g,mx,a.target,bg,d,?_,fun _ h => combo_old h⟩⟩
  apply a.combine (by rw [bg];exact left) right
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with e|h
    · rw [e,move_self,Nat.add_sub_of_le (Nat.le_of_lt ui),hit]
    rw [move_lt h,same _ h]
  intro l;rw [←hit];exact right.mono (Nat.lt_succ_self _) l

end Route
end BM.Table
