import ParenExact
/-!
A pair of exact projections. Strict growth and the location
of a change in the external suffix pass to the projections.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h}

structure TwinView (Z C U V : Table h) (a d s : Nat) : Prop where
  left : Slide U Z a d s
  right : Slide V C a d s
  down : Fall Z C
  agree : Common U V
  low : U.n=a → ∀ i, i < s → Z.p Z.n i = C.p C.n i

namespace TwinView

theorem fixed (w : TwinView Z C U V a d s) (hr : U.n = a → s ≤ r) :
    Z.p Z.n r = move a d (U.p U.n r) ∧ C.p C.n r = move a d (V.p V.n r) := by
  have := w.agree.len
  rw [w.left.len,w.right.len,w.left.row w.left.le (Nat.le_refl _) hr,
    w.right.row w.right.le (Nat.le_refl _) (by intro eq;apply hr;omega)]
  exact ⟨rfl,rfl⟩

theorem same (w : TwinView Z C U V a d s) (e : Z.p Z.n r=C.p C.n r) :
    U.p U.n r=V.p V.n r := by
  by_cases h : U.n=a ∧ r<s
  · have n := h.1
    have len := w.agree.len
    have h1 : a < Z.n ∨ a = Z.n := Nat.lt_or_eq_of_le (by rw [w.left.len];omega)
    rw [n,←len,n,←w.left.old (.inr ⟨rfl,h.2⟩),←w.right.old (.inr ⟨rfl,h.2⟩)]
    rcases h1 with lt|eq
    · exact (w.down.old lt _).symm
    rw [w.down.size,←eq] at e
    exact e
  have c := w.fixed (by omega : U.n=a → s ≤ r)
  rw [c.1,c.2] at e
  exact move_eq_iff.mp e

theorem above (w : TwinView Z C U V a d s) : U=V ∨ V ≺ₗ U := by
  have hn := w.agree.len
  have e := w.down.common.len
  by_cases eq : Z=C
  · exact .inl (w.agree.eq fun i _ => w.same (by rw [eq]))
  obtain ⟨r,diff⟩ := w.down.strict_diff eq
  have lt := diff.lt
  rw [e] at lt
  have c := w.fixed (r := r) (by
    intro h
    apply Nat.le_of_not_gt
    intro l
    have f := w.low h _ l
    rw [e] at f;omega)
  have lt' : C.p C.n r < Z.p Z.n r := by rw [e];exact lt
  rw [c.1,c.2] at lt'
  have v : V.p V.n r < U.p U.n r := Nat.lt_of_not_ge (fun f => Nat.not_le_of_lt lt' (move_le_iff.mpr f))
  have := w.left.pos
  have := w.left.le
  right
  refine (Diff.mk (by omega : 0 < U.n) (by omega : U.n ≤ V.n) (Nat.le_refl _)
    (fun _ h _ => (w.agree.past h _).symm) ?_ (by rw [←hn] at v;exact v) :
      Diff V U U.n r).lex
  intro i hi
  have f := (w.same (r := i) (by rw [←e];exact (diff.rows i hi).symm)).symm
  rw [←hn] at f;exact f

theorem out (w : TwinView Z C U V a d s) (z : OutAt Z C a r)
    (lim : U.n=a → s ≤ r) : OutAt U V a r := by
  have g := w.fixed lim
  have l : U.p U.n r = Z.p Z.n r := (move_eq_iff (u := a) (d := d)).mp (by rw [←g.1,move_lt z.left])
  have p : V.p V.n r = C.p C.n r := (move_eq_iff (u := a) (d := d)).mp (by rw [←g.2,move_lt z.right])
  exact ⟨z.row,by rw [l];exact z.src,by rw [l];exact z.left,by rw [p];exact z.ref,
    by rw [p];exact z.right,fun _ h => w.same (z.low _ h)⟩

end TwinView

end BM.Table
