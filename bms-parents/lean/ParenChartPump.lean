import ParenChart
/-!
Expansion commutes with a change of the prefix as long as
the controller cuts strictly after that prefix.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Chart
theorem rebuild (w : Chart X U a k f) (orig : X.take a=Y.take a) (lo : a≤Y.n)
    (new : U.take (a+k)=V.take (a+k)) (len : V.n=Y.n+k)
    (exactRow : ∀ ⦃i⦄, a<i → i≤Y.n → ∀ ⦃r⦄, 0<r → V.p (i+k) r=f (Y.p i r)) :
    Chart Y V a k f := by
  obtain ⟨D,g,bg⟩ := w.freshWith orig lo
  have eq : D=V := by
    refine Table.ext (g.len.trans len.symm) ?_
    intro i _ hi r hr _
    rcases Nat.lt_or_ge (a+k) i with l|l
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤i)
      rw [Nat.add_comm k j]
      have := g.len
      rw [g.outside (by omega : a<j) (by omega) hr,exactRow (by omega) (by omega) hr]
    exact common_initial (bg.symm.trans new) l _
  exact eq ▸ g

theorem comm (w : Chart X U a k f) (gt : a<i) (j d : Nat) :
    f (move i d j)=move (i+k) d (f j) := by
  rcases Nat.lt_or_ge j i with lt|le
  · rw [move_lt lt,move_lt]
    by_cases old : j ≤ a
    · have := w.old old;omega
    rw [w.shift (by omega : a<j)];omega
  rw [move_ge le,w.shift (by omega : a<j+d),w.shift (by omega : a<j),
    move_ge (by omega : i+k≤j+k)];omega

theorem turn (w : Chart X U a k f) (l : X.Live) (ha : a<X.root) :
    Chart X.turn U.turn a k f := by
  have a1 := Nat.lt_trans ha l.lt
  have s := w.len
  have u := w.live l (w.last a1)
  have e := w.root l ha
  have dw := w.width l ha
  apply w.rebuild
  · exact take_same _ (by omega) (by rw [turn_n];omega)
      fun _ hi _ => (turn_old (by omega) _).symm
  · rw [turn_n];omega
  · exact take_same _ (by omega) (by rw [turn_n];omega)
      fun _ hi _ => (turn_old (by omega) _).symm
  · rw [turn_n,turn_n,s,dw];omega
  intro i hi hu r hr
  rw [turn_n] at hu
  rcases Nat.lt_trichotomy i X.n with lt|eq|gt
  · rw [turn_old lt,turn_old (by omega : i+k<U.n),w.outside hi (by omega) hr]
  · subst i
    rw [l.turn_seam,←s,u.turn_seam,seam,seam,w.top_eq a1]
    split
    · exact w.last_p a1 hr
    rw [e,w.outside ha (Nat.le_of_lt l.lt) hr]
  have g := l.root_w
  have a2 : X.w≤i := by omega
  have b : X.root<i-X.w := by omega
  have c : i-X.w≤X.n := by omega
  rw [show i+k=(i-X.w+k)+U.w by omega,u.turn_copy (by omega : U.root<i-X.w+k)
    (by omega),dw,e,w.outside (by omega) c hr]
  conv => rhs;rw [show i=i-X.w+X.w by omega,l.turn_copy b c,w.comm ha]

theorem pump (w : Chart X U a k f) (l : X.Live) (ha : a<X.root) (d : Nat) :
    Chart (X.pump d) (U.pump d) a k f := by
  induction d with
  | zero => exact w
  | succ d ih =>
    rw [pump_succ,pump_succ]
    exact ih.turn (l.pump d) (by rw [l.pump_root];omega)

end Chart
end BM.Table
