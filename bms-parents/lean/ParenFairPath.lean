import ParenFairStep
/-!
Relative order gives a genuine finite descent. The last
generator can be computed with the original scan function.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Band.pursue (w : Band P n t m) (q : Fair Q n t m) (lt : Q ≺ₗ P)
    (len : P.n ≤ Q.n) (fix : P.take (n-1)=Q.take (n-1)) :
    Via n t m P Q := by
  induction hn : P.score Q.n using Nat.strongRecOn generalizing P with
  | ind j ih =>
    have z := w.trial q lt len fix
    apply z.step.trans
    rcases (lex_total (Q.gate P |>.roll Q.n) Q).resolve_left z.upper with eq|gt
    · rw [eq];exact .crop (.refl _)
    exact ih _ (by rw [←hn];exact (roll_decline lt len).score len) z.next gt
      (Nat.le_of_eq (z.live.roll_n _)) z.same rfl

theorem Band.reaches (w : Band P n t m) (q : Fair Q n t m) (big : ¬P ≺ₗ Q)
    (fix : P.take (n-1)=Q.take (n-1)) : Via n t m P Q := by
  have s := w.start
  have a := q.start
  have L : (P.take Q.n).n ≤ Q.n := by rw [take_n];omega
  apply Via.trans (.crop (P.take_pre Q.n))
  rcases lex_total (P.take Q.n) Q with lt|eq|gt
  · by_cases hi : Q.n ≤ P.n
    · exact False.elim (big ((P.take_pre _).lex_reflect (by rw [take_n];omega) lt))
    rw [P.take_all (by omega)] at lt;exact False.elim (big lt)
  · rw [eq];exact .crop (.refl _)
  apply (w.pre (P.take_pre _) (by rw [take_n];omega)).pursue q gt L
  rwa [take_take,Nat.min_eq_right (by omega : n-1 ≤ Q.n)]

structure LogEnd (Q G : Table h) (n t m : Nat) : Prop where
  fair : Fair G n t m
  live : G.Live
  short : G.n ≤ Q.n
  high : n ≤ G.root ∨ 1<G.top
  eq : Q=G.roll Q.n

theorem LogEnd.diff (z : LogEnd Q G n t m) : Diff Q G G.n G.top := by
  have d := z.live.roll_diff z.short
  rw [←z.eq] at d;exact d

theorem LogEnd.pre (z : LogEnd Q G n t m) : Pre Q (G.expand Q.n) := by
  have p : Pre (G.roll Q.n) (G.expand Q.n) := (G.expand Q.n).take_pre _
  rw [←z.eq] at p;exact p

theorem Fair.last (w : Fair P n t m) (q : Fair Q n t m) (lt : Q ≺ₗ P)
    (len : P.n ≤ Q.n) (fix : P.take (n-1)=Q.take (n-1)) (G : Table h) :
    LogEnd Q (Q.scan P G).2 n t m := by
  induction P,G using scan.induct Q with
  | case1 P G test ih =>
    have z := w.trial q lt len fix
    rw [scan,dif_pos test]
    have g := w.pre z.pre z.zone.start
    have l := z.live.roll_n Q.n
    rcases (lex_total ((Q.gate P).roll Q.n) Q).resolve_left z.upper with eq|gt
    · rw [scan,dif_neg (by rw [eq];exact fun e => e.1.ne rfl)]
      exact ⟨g,z.live,z.small,z.high,eq.symm⟩
    exact ih (g.roll z.live z.high z.small z.cap) gt (Nat.le_of_eq l) z.same
  | case2 P G stop => exact False.elim (stop ⟨lt,len⟩)

end BM.Table
