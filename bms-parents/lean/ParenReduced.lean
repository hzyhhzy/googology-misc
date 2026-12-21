import ParenShort
/-!
Replace the skipped high parents at x by the high parents of b.
This gives a genuine ordinary table. No assumption about the
subsequent continuation is used here.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


namespace Skip

theorem lowerCrown (w : Skip P x b r u) : Crown P x r b :=
  ⟨w.mp,Nat.lt_trans w.ux w.ub,w.bx,w.le,by have := w.row;omega,w.hh,w.xb⟩

theorem inner (w : Skip P x b r u) (hi : b < i) (hi' : i < x) (v : Chain P (r-1) x i) :
    b ≤ P.p i r := by
  have c := w.xb.squeeze v (Nat.le_of_lt hi)
  have z := w.latest i hi hi' v
  by_cases lt : P.p i r < b
  · have f := w.interval hi' (by have := w.row;omega : 0 < r) (.one _ _ _) c (Nat.le_of_lt lt)
    have h := (f.next (Nat.ne_of_gt lt)).le
    have := w.low;omega
  omega

theorem rejoin (w : Skip P x b r u) : Chain P r (P.p x (r-1)) b := by
  by_cases c : Chain P r (P.p x (r-1)) b
  · exact c
  obtain ⟨i,d,lt,low⟩ := w.mp.find_jump (by have := w.row;omega : 0 < r) w.le (.one _ _ _) w.path c
  exact False.elim ((Nat.not_lt_of_ge (w.inner lt
    (Nat.lt_of_le_of_lt d.le (P.lt w.pos _)) (.step d))) low)

theorem lowerOrd (w : Skip P x b r u) : (P.inheritAt x r b).Ordinary := by
  have t := w.lowerCrown
  have h := w.row
  have old : ∀ ⦃i k s⦄, i < x → Chain P s i k → Chain (P.inheritAt x r b) s i k :=
    fun _ _ _ hi c => c.same fun _ _ ke => t.old (Nat.lt_of_le_of_lt ke hi) _
  intro i hi s
  rw [t.size] at hi
  rcases Nat.eq_or_lt_of_le hi with e|l
  · subst i
    rcases Nat.lt_trichotomy (s+1) r with lo|eq|ge
    · rw [t.under (by omega : s < r),t.under lo]
      apply old (P.lt w.pos _)
      have c := w.early _ (Nat.succ_pos _) lo
      exact c
    · rw [t.under (by omega : s < r),t.high (by omega : r ≤ s+1),eq]
      apply old (P.lt w.pos _)
      rw [show s=r-1 by omega]
      exact w.rejoin.trans (.one _ _ _)
    rw [t.high (by omega : r ≤ s),t.high (by omega : r ≤ s+1)]
    apply old (Nat.lt_of_le_of_lt (P.le _ _) w.bx)
    have c := (w.prior w.bx) b (Nat.le_of_eq w.crown.nt.symm) s
    rw [P.take_p (Nat.le_refl _),P.take_p (Nat.le_refl _)] at c
    exact c.pre (P.take_pre _) (by rw [w.crown.nt];exact P.le _ _)
  rw [t.old l,t.old l]
  apply old (Nat.lt_of_le_of_lt (P.le _ _) l)
  have := w.le
  have c := (w.prior l) i (by rw [take_n];omega) s
  rw [P.take_p (Nat.le_refl _),P.take_p (Nat.le_refl _)] at c
  exact c.pre (P.take_pre _) (by rw [take_n];have := P.le i s;omega)

theorem lowerDrop (w : Skip P x b r u) : (P.inheritAt x r b).drop.Standard := by
  rw [w.lowerCrown.common.drop];exact w.drop

theorem lowerDiff (w : Skip P x b r u) : Diff (P.inheritAt x r b) (P.take x) x r := by
  have c := w.lowerCrown
  refine ⟨w.pos,Nat.le_of_eq c.size.symm,Nat.le_of_eq w.len.symm,?_,?_,?_⟩
  · intro i hi s;rw [c.old hi,P.take_p (Nat.le_of_lt hi)]
  · intro s hs;rw [c.under hs,P.take_p (Nat.le_refl _)]
  rw [c.high (Nat.le_refl _),P.take_p (Nat.le_refl _),w.edge]
  exact w.low

theorem lowerFall [R : Rank h] (w : Skip P x b r u)
    (ht : (P.take x).top = r) (path : Chain P r u t) (pos : 0 < t)
    (tie : P.Tie (r-1) t b) : Fall (P.take x) (P.inheritAt x r b) := by
  have c := w.mp.mono (by have := w.le;have := w.bx;have := w.ub;omega : u ≤ P.n)
    path (Nat.sub_le r 1)
  have f := w.lastCrown.low c pos
  have eq : P.inheritAt x r b = P.inheritAt x r t := by
    apply Table.ext (w.lowerCrown.size.trans f.size.symm)
    intro i _ hi s _ _
    rw [w.lowerCrown.size] at hi
    rcases Nat.eq_or_lt_of_le hi with e|l
    · subst i
      rcases Nat.lt_or_ge s r with lt|ge
      · rw [f.under lt,w.lowerCrown.under lt]
      rw [f.high ge,w.lowerCrown.high ge,tie _ (by have := w.row;omega)]
    rw [f.old l,w.lowerCrown.old l]
  rw [eq];exact w.transit ht path pos

end Skip
end BM.Table
