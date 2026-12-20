import BMRaise
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

theorem Common.diff (d : Common P Q) (l : P ≺ₗ Q) : ∃ r, Diff P Q P.n r := by
  have ht := l.difference (Nat.le_of_eq d.len.symm)
  have h : P.mismatch Q = P.n := by
    rcases Nat.eq_or_lt_of_le ht.left with e|e
    · exact e
    have h := ht.lt
    rw [d.past e] at h;omega
  rw [h] at ht
  exact ⟨_,ht⟩

theorem Fall.strict_diff (d : Fall P Q) (e : P ≠ Q) : ∃ r, Diff Q P P.n r := by
  rw [←d.size]
  exact d.common.flip.diff (d.desc.lex e)

theorem Fall.after_live (d : Fall P Q) (l : Q.Live) : ∃ r, Diff Q.lower P P.n r :=
  (d.trans (.lower l)).strict_diff (by
    intro e
    have t := d.desc.noLess
    rw [e] at t
    exact t l.lower_diff.lex)

theorem Live.keep_path (l : P.Live) (hr : r ≤ P.top) :
    Chain P r (P.p P.n r) (P.lower.p P.lower.n r) := by
  rcases Nat.eq_or_lt_of_le hr with e|e
  · rw [e,l.lower_high (Nat.le_refl _),←l.root_eq];exact .one _ _ _
  rw [l.lower_low e];exact .refl _

namespace Orbit

theorem column (w : Orbit C G d) (e : C.n = G.root+d*G.w) (r : Nat) :
    C.lower.p C.lower.n r = (G.pump d).p (G.root+d*G.w) r := by
  rw [w.fit.eq (Nat.le_refl _),w.critical.live.lower_n,e,lower_old (by
    rw [w.live.pump_n];have := w.live.lt;omega)]

theorem tail (w : Orbit C G d) (e : C.n = G.root+d*G.w) (hr : G.top ≤ r) :
    C.lower.p C.lower.n r = G.p G.root r := by
  rw [w.column e,w.live.pump_head _ _ hr]

end Orbit

namespace Stage

theorem head_ready (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    CanRaise P G.root G.top := by
  refine ⟨w.input,w.live.pos,by rw [w.n,e];exact w.lt,w.live,?_⟩
  rw [(w.through e).2 _ (Nat.le_refl _),w.tail e (Nat.le_refl _),w.prior w.live.lt]

theorem head_diff (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    ∃ r, G.top < r ∧ Diff C.lower P P.n r := by
  obtain ⟨r,h⟩ := w.steps.after_live w.critical.live
  refine ⟨r,?_,h⟩
  have z := h.lt
  have hn := w.trail.common.len
  by_cases hr : r ≤ G.top
  · rw [(w.through e).2 _ hr,hn] at z;omega
  omega

theorem head_up (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    ∃ r, G.top < r ∧ Diff G (P.raiseAt G.root G.top) G.root r := by
  obtain ⟨r,hr,b⟩ := w.head_diff e
  have a := w.head_ready e
  have hn := w.trail.common.len
  refine ⟨r,hr,w.live.pos,Nat.le_of_lt w.live.lt,Nat.le_refl _,?_,?_,?_⟩
  · intro i hi s
    rw [P.raise_past hi,w.prior (Nat.lt_trans hi w.live.lt)]
  · intro s hs
    rcases Nat.lt_or_ge s G.top with h|h
    · rw [P.raise_low _ (Nat.le_of_lt h),w.prior w.live.lt]
    rw [a.high h,←b.rows s hs,hn,w.tail e h]
  rw [a.high (Nat.le_of_lt hr)]
  have h := b.lt
  rw [hn,w.tail e (Nat.le_of_lt hr),←hn] at h
  exact h

theorem head_fall (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    Fall (P.raiseAt G.root G.top) (C.raiseAt G.root G.top) := by
  have c := w.toOrbit
  have o := w.input
  have u := w.steps
  clear w
  induction u with
  | refl => exact .refl _
  | @step X Y l st ih =>
    have w : Stage X Y G d := ⟨c,o,.step l st⟩
    have ht := (w.through e).1
    have z := w.head_ready e
    apply Fall.step (by unfold Live;rw [z.top ht];exact l)
    rw [z.commute ht]
    exact ih e c o.lower

theorem head_bridge (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    Chain (P.raiseAt G.root G.top) (G.top+1) G.root (P.p G.root (G.top+1)) := by
  have c := w.toOrbit
  have o := w.input
  have u := w.steps
  have h : Chain P (G.top+1) (P.p P.n (G.top+1)) (C.lower.p C.lower.n (G.top+1)) := by
    clear w
    induction u with
    | refl => exact c.critical.live.keep_path (c.high e)
    | @step X Y l st ih =>
      have w : Stage X Y G d := ⟨c,o,.step l st⟩
      exact (l.keep_path (w.through e).1).trans
        ((Fall.lower l).common.flip.path (X.lower.lt (by rw [l.lower_n];exact l.npos) _)
          (ih e c o.lower))
  have z := w.head_ready e
  apply Chain.step
  rw [z.high (Nat.le_succ _),w.prior w.live.lt,←w.tail e (Nat.le_succ _)]
  exact h.same fun _ _ hi => P.raise_past
    (Nat.lt_of_le_of_lt hi (z.small (Nat.le_succ _))) _ _

end Stage

theorem Orbit.head_lower (w : Orbit C G d) (e : C.n = G.root+d*G.w) :
    (C.raiseAt G.root G.top).lower = G.take G.root := by
  have a := w.base.head_ready e
  rw [a.commute (w.high e)]
  have z := a.lower (w.high e)
  apply Table.ext (by rw [raise_n,take_n,Nat.min_eq_left (Nat.le_of_lt w.live.lt)])
  intro i _ hi r _ _
  rw [raise_n] at hi
  rw [G.take_p hi]
  by_cases eq : i = G.root ∧ G.top < r
  · rw [eq.1,z.high (Nat.le_of_lt eq.2),w.tail e (Nat.le_of_lt eq.2)]
  have he := w.live.lt
  have := w.left
  have := w.lt
  rw [C.lower.raise_fixed hi (by omega),lower_old (by omega : i < C.n),
    w.old (by omega : i < G.n)]

end BM.Table
