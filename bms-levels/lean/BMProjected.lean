import BMProjectFall
/-!
The critical quotient lowers to an actual prefix of T(G). This
identifies its reference column without ever normalizing a proper
piece of the input recursively.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

theorem Live.first_seam (l : G.Live) (hd : 0 < d) (r : Nat) :
    (G.pump d).p G.n r = G.seam r := by
  obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le hd
  subst d
  rw [pump_add,Table.pump_old (by rw [l.pump_n];have := l.wpos;omega : G.n < (G.pump 1).n)]
  exact l.turn_seam _

namespace Stage

theorem behind (w : Stage P C G d) (e : G.root+d*G.w < C.n) : Pre G.lower P := by
  have hg := w.le
  have hn := w.n
  refine ⟨by rw [w.live.lower_n];omega,?_⟩
  intro i hi r
  rw [w.live.lower_n] at hi
  rcases Nat.eq_or_lt_of_le hi with h|h
  · rw [h,w.live.lower_last,w.prev (by omega : G.n < P.n),w.live.first_seam w.pos]
  rw [lower_old h,w.prior h]

theorem body_fall (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    Fall (P.project G.root (G.root+d*G.w)) (C.project G.root (G.root+d*G.w)) := by
  have c := w.toOrbit
  have o := w.input
  have z := w.steps
  clear w
  induction z with
  | refl => exact .refl _
  | @step X Y l st ih =>
    have w : Stage X Y G d := ⟨c,o,.step l st⟩
    exact (w.deck e).desc.trans (ih e c o.lower)

theorem body_le (w : Stage P C G d) :
    (P.project G.root (G.root+d*G.w)).n ≤ G.n := by
  rw [project_n,Nat.add_sub_cancel_left,w.n]
  have := w.right
  omega

end Stage

namespace Orbit

theorem clear (w : Orbit C G d) (e : G.root+d*G.w < C.n) :
    C.lower.cutAt G.root (G.root+d*G.w) = 0 := by
  apply (cutAt_spec w.live.pos).mpr
  intro r _
  rw [w.inside_column e]
  exact no_mid _ _ _

theorem steady (w : Orbit C G d) (e : G.root+d*G.w < C.n) :
    ¬C.Slips G.root (G.root+d*G.w) G.top := by
  intro f
  have z := w.base.deck e
  have c := z.at_slip f
  rw [w.clear e] at c
  have := z.point_pos
  omega

theorem body_lower (w : Orbit C G d) (e : G.root+d*G.w < C.n) :
    (C.project G.root (G.root+d*G.w)).lower =
      G.lower.take (C.project G.root (G.root+d*G.w)).n := by
  have a := w.base.deck e
  have z : (C.project G.root (G.root+d*G.w)).n ≤ G.lower.n := by
    rw [w.live.lower_n];exact w.base.body_le
  have m := w.base.body_le
  have n := w.critical.live.lower_n
  have len := (Fall.lower w.critical.live).common.projected G.root (G.root+d*G.w)
  rw [a.commute (w.steady e)]
  apply Table.ext (by rw [take_n,Nat.min_eq_left z,len.len])
  intro i _ hi r hr _
  rw [←len.len] at hi
  rw [G.lower.take_p hi]
  rcases Nat.eq_or_lt_of_le hi with he|he
  · subst i
    rw [len.len,project_clear w.live.pos a.av (by omega) (w.clear e) hr,
      w.inside_column e,sink_move,project_n,n,Nat.add_sub_cancel_left]
  have := a.short
  rw [C.lower.project_past (by rw [←len.len];exact he),
    lower_old (by omega : i < C.n),lower_old (by omega : i < G.n),
    w.old (by omega : i < G.n)]

theorem body_std (w : Orbit C G d) (e : G.root+d*G.w < C.n) :
    (C.project G.root (G.root+d*G.w)).lower.Standard := by
  rw [w.body_lower e]
  exact (w.std.lower w.live).take _

theorem body_full (w : Orbit C G d) (e : C.n = G.n+d*G.w) :
    C.project G.root (G.root+d*G.w) = G := by
  have a := w.full e
  have hv : G.root+d*G.w < C.n := by have := w.live.lt;omega
  have z := w.base.deck hv
  have clear : C.cutAt G.root (G.root+d*G.w) = 0 := by
    apply (cutAt_spec w.live.pos).mpr
    intro r _
    rw [a,w.live.pump_n,w.live.pump_copy w.live.lt (Nat.le_refl _)]
    exact no_mid _ _ _
  have len : (C.project G.root (G.root+d*G.w)).n = G.n := by
    rw [project_n,Nat.add_sub_cancel_left,e,Nat.add_sub_cancel]
  apply Table.ext len
  intro i _ hi r hr _
  rcases Nat.eq_or_lt_of_le hi with h|h
  · subst i
    rw [project_clear w.live.pos z.av hv clear hr,len,a,w.live.pump_n,
      w.live.pump_copy w.live.lt (Nat.le_refl _),sink_move]
  rw [C.project_past h,w.old (by omega : i < G.n)]

end Orbit
end BM.Table
