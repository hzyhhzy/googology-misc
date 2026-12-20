import RiseRaw
/-! Construct a fresh unexpanded prefix and establish its legality. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


theorem Raw.ordinary (w : Raw P a m S T) (pre : (P.take a).Ordinary)
    (size : P.n ≤ a+S.span) : P.Ordinary := by
  intro i hi r
  by_cases ea : i ≤ a
  · rw [← P.take_p ea,← P.take_p ea]
    exact (pre _ (by rw [take_n];omega : i ≤ (P.take a).n) _).pre
      (P.take_pre _) (Nat.le_trans ((P.take a).le _ _) (by rw [take_n];omega))
  rcases Nat.eq_or_lt_of_le (Nat.le_trans hi size) with e|e
  · subst i
    by_cases hz : S.mass + T.len < r+1
    · rw [P.above_control (by rw [w.ctrl];exact hz : P.control (a+S.span) < r+1)]
      exact .zero _ _ _
    have u : r+1 ≤ (S.leaf a T).len := by rw [Spine.leaf_len];omega
    have u' : r+1 ≤ m := by have := w.small;omega
    rw [w.last (Nat.succ_pos _)]
    by_cases hr : r = 0
    · subst r;rw [P.base];exact w.tracking.reach Nat.one_pos u u'
    rw [w.last (by omega : 0 < r)]
    exact w.tracking.order (by omega) (by omega) u u'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
  exact (w.head (by omega) (by omega)).regular (.refl _) r

def fresh (P : Table h) (a : Nat) (S : Spine) (T : Tail) : Table h :=
  build h (a+S.span) fun i r => if i ≤ a then P.p i r else S.raw a T (i-a) r

@[simp] theorem fresh_n (P : Table h) (a : Nat) (S : Spine) (T : Tail) :
    (fresh P a S T).n = a+S.span := rfl

theorem fresh_old (P : Table h) (S : Spine) (T : Tail) (hi : i ≤ a) (r : Nat) :
    (fresh P a S T).p i r = P.p i r := by
  by_cases e : i = 0
  · simp [e]
  by_cases f : r = 0
  · simp [f]
  by_cases g : h < r
  · rw [above _ g,above _ g]
  unfold fresh
  rw [build_p (by omega) (by omega) (by omega),if_pos hi]
  rw [if_pos hi]
  exact P.lt (by omega) _

theorem fresh_take (P : Table h) (ha : a ≤ P.n) (S : Spine) (T : Tail) :
    (fresh P a S T).take a = P.take a := by
  apply Table.ext (by rw [take_n,take_n,fresh_n];omega)
  intro i _ hi r _ _
  rw [take_n] at hi
  rw [take_p _ (by omega : i ≤ a),take_p _ (by omega : i ≤ a),fresh_old P _ _ (by omega)]

theorem Seed.raw (w : Seed P a m S T) : Raw (fresh P a S T) a m S T := by
  refine ⟨w.fixed (by rw [fresh_n];omega) (fun _ hi => fresh_old P _ _ hi),Nat.le_refl _,?_⟩
  intro i r hi hi' hr
  by_cases e : h < r
  · rw [above _ e]
    rcases Nat.eq_or_lt_of_le hi' with l|l
    · subst i
      rw [Spine.raw_last]
      exact ((S.leaf a T).zero (.inr (by
        rw [Spine.leaf_len];have := w.small;have := w.height;have := w.legal.depth_le;omega))).symm
    rw [S.raw_head _ _ hi l,if_neg (by have := (Spine.level w.legal hi).2;omega : ¬r ≤ S.atDepth i)]
  unfold fresh
  rw [build_p (by omega) hr (by omega)]
  · rw [if_neg (by omega : ¬a+i ≤ a),Nat.add_sub_cancel_left]
  rw [if_neg (by omega : ¬a+i ≤ a),Nat.add_sub_cancel_left]
  exact S.raw_lt a T w.track.le hi hi' hr

theorem Seed.fresh_ordinary (w : Seed P a m S T) (o : P.Ordinary) :
    (fresh P a S T).Ordinary := by
  apply w.raw.ordinary _ (Nat.le_refl _)
  rw [fresh_take _ w.le];exact o.take _

theorem Seed.splice (w : Seed P a m S T) (o : P.Ordinary)
    (det : Detached P a s p) (path : Chain P 1 p a) (hs : 0 < s) :
    ∃ Q, Slot P Q a s p (a+S.span) ∧ P.take a = Q.take a ∧ Q.Ordinary ∧
      Raw Q a m S T ∧ Pre (fresh P a S T) Q := by
  let U := fresh P a S T
  have ha : a ≤ U.n := by unfold U;rw [fresh_n];omega
  have slot := det.slot ha (fun _ _ e => fresh_old _ _ _ e.le _)
  have pre := P.stitch_pre U p
  have e : P.take a = (P.stitch U p).take a :=
    (fresh_take P w.le S T).symm.trans (pre.small ha)
  refine ⟨_,slot,e,?_,w.raw.ext pre,pre⟩
  apply slot.ordinary_of_prefix o path hs pre (w.fresh_ordinary o)
    (w.raw.path (Nat.le_refl _) ha (Nat.le_refl _))
  rw [←fresh_old P S T (Nat.le_refl a)]
  exact .one _ _ _

end BM.Table.Rise
