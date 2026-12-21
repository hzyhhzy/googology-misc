import ParenTrial
/-!
Use a lower-bound induction hypothesis at a later seam.
Every column from the previous periods remains available.
-/
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Waiting (S U T : Table h) (n : Nat) : Prop
    extends Stand (S.pump (n+1)) U T S.root (S.pump n).n S.top where
  live : S.Live
  ms : S.Marked

namespace Waiting
theorem before (w : Waiting X U V n) : Pre (X.expand n) V := by
  have v := w.live
  have b := w.bn
  have ax := (v.pump n).npos
  rw [v.expand]
  refine ⟨by rw [drop_n];omega,?_⟩
  intro x hx r
  rw [drop_n] at hx
  rw [drop_p (by omega : x<(X.pump n).n),w.atPoint (.inl (by omega)),pump_succ,
    turn_old (by omega : x<(X.pump n).n)]

theorem earlier (w : Waiting X U V n) : X.n≤(X.pump n).n := by
  rw [w.live.pump_n];omega

theorem atFirst (w : Waiting X U V n) (hr : r<X.top) :
    Chain V r (X.pump n).n X.n := by
  have l := w.live
  have v := l.turn.pump_ret (w.ms.turn l) (by rw [l.turn_top];exact hr : r<X.turn.top) n
  rw [l.turn_root,l.turn_w,←l.pump_n n] at v
  have q : X.turn.pump n=X.pump (n+1) := by rw [Nat.add_comm n 1,pump_add];rfl
  rw [q] at v
  exact v.same fun _ _ hi => w.atPoint (by omega)

theorem read (w : Waiting X U V n) (hx : x<X.n ∨ x=X.n ∧ r<X.top) :
    V.p x r=X.p x r := by
  have := w.earlier
  rw [w.atPoint (by omega : x<(X.pump n).n ∨ x=(X.pump n).n ∧ r<X.top)]
  rcases hx with lt|⟨rfl,hr⟩
  · exact pump_old lt _ _
  have l := w.live
  have f := l.expand_seam (Nat.succ_pos n) r
  rw [l.expand,drop_p (by rw [l.pump_n];have := l.wpos;rw [Nat.succ_mul];omega
    : X.n<(X.pump (n+1)).n),seam,if_pos hr] at f
  exact f

theorem detached (w : Waiting X U V n) (ab : X.root≤b)
    (hp : p<X.n) (z : Detached X b X.top p) : Detached V b X.top p := by
  have l := w.live
  have h := w.earlier
  have u := w.bn
  have y := w.n
  have r0 := w.le
  have v := z.expand hp (n+1)
  have n1 := l.pump_n n
  have n2 := l.expand_n (n+1)
  rw [Nat.succ_mul] at n2
  have v0 := l.wpos
  refine ⟨z.base,by omega,?_⟩
  intro x r px xn hr he
  by_cases le : x<(X.pump n).n ∨ x=(X.pump n).n ∧ r<X.top
  · have eq : V.p x r=(X.expand (n+1)).p x r := by
      rw [w.atPoint le,l.expand,drop_p (by rw [l.pump_n,Nat.succ_mul];omega : x<(X.pump (n+1)).n)]
    rw [eq] at he ⊢
    exact v.safe px (by omega) hr he
  rcases Nat.eq_or_lt_of_le (by omega : (X.pump n).n≤x) with e|e
  · subst x;rw [w.high (by omega : X.top≤r)]
    exact .inl (Nat.lt_of_lt_of_le (U.lt l.pos _) ab)
  let d := (X.pump n).n-X.root
  have eq := w.slide.copy (by unfold d;omega : X.root<x-d) (by unfold d;omega) r
  change V.p (x-d+d) r=move X.root d (U.p (x-d) r) at eq
  rw [Nat.sub_add_cancel (by unfold d;omega : d≤x)] at eq
  rw [eq] at he ⊢
  by_cases a : U.p (x-d) r<X.root
  · rw [move_lt a];exact .inl (by omega)
  rw [move_ge (Nat.le_of_not_gt a)] at he;unfold d at *;omega

end Waiting

variable [R : Rank h]

def Under (P X : Table h) (m t u α j r : Nat) :=
  ∀ ⦃Q U k f⦄, Entrant P Q X U m t u k α f → U.expand r ≺ʳ Q.capAt (j+k) m (f u)

theorem Entrant.defer (w : Entrant P Q X U m t u k α f)
    (pt : P.Station m u j) (uj : u<j) (ok : RoomFor P u α j) (ih : Under P X m t u α j r) (n : Nat) :
    let S := Q.capAt (j+k) m (f u)
    ∃ T, Waiting S (U.expand r) T n ∧ T ≺ʳ S := by
  have c := w.crown pt uj (w.gap pt uj ok)
  obtain ⟨Y,y,eq⟩ := c.buildSeam n
  have d := c.seamCrown n
  obtain ⟨V,v⟩ := Stand.build d w.mu (Nat.le_trans w.before w.entry.target)
    ((c.pastSeam n).trans (same_pre w.bg w.before))
  have b := ih (w.shift v y)
  rw [Function.comp_apply,move_self,Nat.add_sub_of_le y.le,←Nat.add_assoc,eq] at b
  refine ⟨V.expand r,⟨?_,c.live,c.mark⟩,b.thenWeak (c.live.pump_eq _).1⟩
  rw [c.root,c.top]
  exact v.expand w.trunk.live w.trunk.cuts.1 w.trunk.cuts.2 r

end BM.Table
