import BMUpdate
/-! Endpoint inheritance, including partially deleted sets of siblings. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


theorem Region.next (w : Region P i y) (mp : P.Marked) (hy : y < P.n) :
    P.p (y+1) 1 ≤ i :=
  w.edge mp (Nat.lt_succ_self _) hy (Nat.succ_pos _) (Nat.le_of_lt_succ (P.lt (Nat.succ_pos _) _))

theorem Screen.before (reg : Region P i y) (hi : 0 < i) (ok : (P.take y).Standard) :
    Screen P i y := by
  intro h
  have eq : (P.take y).n = y := Nat.min_eq_left reg.le
  have live : (P.take y).Live := by
    by_cases b : (P.take y).top < 1
    · have t := top_zero b
      rw [eq,P.take_p (Nat.le_refl _)] at t
      have := (reg.path.next (by omega)).le;omega
    unfold Live;omega
  have z := Screen.of_good (i := i) (P.take_pre _) ok live
  rw [eq] at z
  exact z h

theorem Edit.standard_before (w : Edit P Q X Z C G d a s p q)
    (hy : y < (Z.quotient G d).n) : (Q.take y).Standard := by
  have eq : (Z.quotient G d).drop = (C.quotient G d).lower.drop := by
    rw [w.base.qlive.lower_drop,w.z.qfall.drop]
  have ok : (Z.quotient G d).drop.Standard := by rw [eq];exact w.lower_ok.take _
  have std := ok.take y
  rw [← w.fresh.take_eq,drop,take_take,take_take,show min (Z.quotient G d).n
    (min ((Q.take (Z.quotient G d).n).n - 1) y) = y by
      rw [take_n];have := w.fresh.le;omega] at std
  exact std

theorem Edit.lower_below (w : Edit P Q X Z C G d a s p q) (hi : i ≤ G.root) :
    Q.p i 1 = P.p i 1 := by
  rcases Nat.eq_or_lt_of_le hi with h|h
  · subst i;exact w.first_row.symm
  exact (w.frame h 1).symm

namespace Update

theorem held_region (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a)
    (hx : X.n ≤ f i) : Region Q i (g i) := by
  have z := w.entry hi ha
  obtain ⟨_,eq,en⟩ := w.holds hi ha hx
  have hi' := Nat.le_trans ha w.span.2.1
  have reg := z.region
  rw [(z.force w.toPivot hi' hx).1] at reg
  have c := reg.prior w.original hi' (Nat.le_of_lt w.anchor)
  rw [en]
  apply w.result.region w.fresh.le
    ((w.z.returns.pre w.fresh (Nat.le_refl _)).trans
      (c.same fun _ _ he => w.lower_below he))
  intro hn
  have n := w.slot.size
  have h1 := reg.next w.original.marked (by omega)
  have h2 := w.slot.left
  have hp := w.span.2.2.1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  have hv : (Z.quotient G d).n+1=q+(k+1) := by omega
  rw [hv]
  have c := w.slot.tail (Nat.succ_pos k) (by omega) 1 (by omega)
  rw [show p+(k+1)=X.n+1 by omega] at c
  rw [←(c.same (by omega)).1];exact h1

theorem early_region (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i)
    (ha : i < G.root) (hx : f i < X.n) : Region Q i (g i) := by
  have z := w.beforeRoot hi ha
  have l := z.region.base
  have m := w.z.extent.1
  have n := w.fresh.le
  have eq := (w.frontEnd ha).trans (if_neg (Nat.ne_of_lt hx))
  have c := z.region.prior w.original (by omega : i ≤ g i) (by omega)
  apply w.result.region (by omega) (c.same fun _ _ he => w.lower_below (by omega))
  intro _
  rw [w.lower_below (by omega : g i+1 ≤ G.root)]
  rcases Nat.lt_or_ge (f i) G.root with lt|ge
  · rw [show g i = f i by omega]
    exact z.region.next w.original.marked (Nat.lt_of_lt_of_le hx w.beginX.le)
  rcases w.kind with ⟨hs,ea,_,hp,_⟩|⟨hs,_⟩
  · have := w.earlier hi (by omega : i ≤ a) hx
    rw [show g i+1=G.root by omega,←w.first hs]
    exact z.region.edge w.original.marked (by omega) w.hv' (by omega)
      (by rw [w.first hs];have := P.lt w.live.pos 1;omega)
  exact False.elim (z.region.stop hx w.beginX.le ha ge (w.path hs))

end Update
end BM.Table
