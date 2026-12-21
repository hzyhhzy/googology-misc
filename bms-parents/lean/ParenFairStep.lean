import ParenFairRoll
/-!
A larger source cannot overshoot a relatively ordered
target. We record only prefix cuts and cropped expansions.
These steps can subsequently be transported to a new parent.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

inductive Via (n t m : Nat) : Table h → Table h → Prop
| crop {P Q : Table h} : Pre Q P → Via n t m P Q
| turn {P : Table h} {x : Nat} : Band P n t m → P.Live → (n ≤ P.root ∨ 1<P.top) →
    P.n ≤ x → x+t<n+n → Via n t m P (P.roll x)
| trans {P Q A : Table h} : Via n t m P Q → Via n t m Q A → Via n t m P A

theorem Via.desc (w : Via n t m P Q) : Desc P Q := by
  induction w with
  | crop e => exact e.desc
  | turn _ l _ _ _ => exact l.roll_desc _
  | trans _ _ a b => exact a.trans b

theorem Band.higher (w : Band P n t m) (q : Band Q n t m)
    (d : Diff Q P P.n r) : n ≤ P.root ∨ 1 < P.top := by
  by_cases a : P.root < n
  · right
    have b := w.root_le d.live a
    have l := d.rpos
    have h := d.top_le
    have k := d.lt
    have y := q.first w.start d.left
    rw [d.live.root_eq] at b
    by_cases e : P.top = 1
    · rw [e] at b;rw [show r=1 by omega] at k;omega
    omega
  exact .inl (by omega)

theorem Band.notBelow (w : Band P n t m) (q : Fair Q n t m)
    (d : Diff Q P P.n r) : ¬ P.roll Q.n ≺ₗ Q := by
  have hp := d.live
  have hq : 0 < Q.n := Nat.lt_of_lt_of_le d.pos d.left
  have high := w.higher q.toBand d
  have e0 := w.start
  intro lt
  have pr : Pre (P.roll Q.n) (P.expand Q.n) := (P.expand Q.n).take_pre _
  have l := lt.difference (Nat.le_of_eq (hp.roll_n _).symm)
  obtain ⟨x,s,e⟩ : ∃ x s, Diff (P.expand Q.n) Q x s := ⟨_,_,l.leftExt pr⟩
  rcases Nat.lt_trichotomy x P.n with h|h|h
  · have f := e.lt
    rw [expand_old h,d.cols x h] at f
    omega
  · subst x
    exact d.gap_lead w.ord q.ord (q.order w.start (w.read hp high (.inl rfl))) e hq
  exact hp.noLater_pair w.ord q.ord (fun _ _ a b => q.order (Nat.le_trans w.start b) (w.read hp high a))
    (q.inner e0) e h

structure Trial (P Q G : Table h) (n t m : Nat) : Prop where
  zone : Band G n t m
  live : G.Live
  small : G.n ≤ Q.n
  high : n ≤ G.root ∨ 1<G.top
  base : G.take (n-1)=Q.take (n-1)
  pre : Pre G P
  cap : Q.n+t<n+n
  upper : ¬G.roll Q.n ≺ₗ Q

theorem Band.trial (w : Band P n t m) (q : Fair Q n t m) (lt : Q ≺ₗ P)
    (len : P.n ≤ Q.n) (fix : P.take (n-1)=Q.take (n-1)) :
    Trial P Q (Q.gate P) n t m := by
  have d := gate_diff lt len
  have e := Q.gate_pre P
  have ini : n ≤ (Q.gate P).n := by
    by_cases low : (Q.gate P).n ≤ n-1
    · have g := d.lt;rw [e.eq (Nat.le_refl _),common_initial fix low] at g;omega
    omega
  have g := w.pre e ini
  refine ⟨g,d.live,d.left,g.higher q.toBand d,?_,e,q.width,g.notBelow q d⟩
  apply Eq.trans _ fix
  exact take_same _ (by omega) (by have := e.le;omega)
    (fun _ hi => e.eq (by omega))

theorem Diff.cutEq (d : Diff X Y i r) (l : j<i) : X.take j=Y.take j :=
  take_same _ (Nat.le_trans (Nat.le_of_lt l) d.left)
    (Nat.le_trans (Nat.le_of_lt l) d.right) (fun _ hi => d.cols _ (by omega))

namespace Trial
theorem next (z : Trial P Q G n t m) : Band (G.roll Q.n) n t m :=
  z.zone.roll z.live z.high z.small z.cap

theorem step (z : Trial P Q G n t m) : Via n t m P (G.roll Q.n) :=
  .trans (.crop z.pre) (.turn z.zone z.live z.high z.small z.cap)

theorem same (z : Trial P Q G n t m) :
    (G.roll Q.n).take (n-1)=Q.take (n-1) := by
  have := z.zone.start;have := z.zone.before
  exact ((z.live.roll_diff z.small).cutEq (by omega : n-1<G.n)).trans z.base

end Trial
end BM.Table
