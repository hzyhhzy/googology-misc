import BMScreen
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Stage.fail_order (w : Stage X C G d) (hi : i ≤ G.root) : ¬Ordered X i := by
  intro o
  exact w.conflict.2 (o hi w.conflict.1)

theorem Stage.force_row (w : Stage X C G d) (hi : i ≤ G.root)
    (hr : 0 < r) (hp : 0 < X.p X.n r) (he : X.p X.n r < i)
    (ord : Ordered (X.erase r) i) : OutAt X C i r := by
  have orb := w.toOrbit
  have o := w.input
  have d := w.steps
  clear w
  induction d with
  | refl => exact ⟨hr,hp,he,hp,he,fun _ _ => rfl⟩
  | @step X Y l d ih =>
    have g : Stage X.lower Y G _ := ⟨orb,o.lower,d⟩
    have h : r ≤ X.top := by
      by_cases e : X.top < r
      · rw [top_zero e] at hp;omega
      omega
    have lo : ∀ j, j < r → X.p X.n j = X.lower.p X.lower.n j :=
      fun _ ht => (l.lower_low (Nat.lt_of_lt_of_le ht h)).symm
    rw [erase_eq (Fall.lower l).common hr lo] at ord
    have nex : X.lower.p X.lower.n r < i := Nat.lt_of_le_of_lt (l.keep_path h).le he
    by_cases hz : X.lower.p X.lower.n r = 0
    · have low : X.lower.top < r := o.lower.marked.ctrl_le (Nat.le_refl _) hr hz
      have eq : X.lower.erase r = X.lower := by
        apply (X.lower.weaken_common r 0).eq
        intro j _
        rcases Nat.lt_or_ge j r with lt|ge
        · exact X.lower.weaken_low _ lt
        change (X.lower.erase r).p X.lower.n j = X.lower.p X.lower.n j
        rw [X.lower.erase_above hr ge,top_zero (by omega : X.lower.top < j)]
      rw [eq] at ord
      exact False.elim (g.fail_order hi ord)
    have z := ih (by omega) nex ord orb o.lower
    exact ⟨hr,hp,he,z.ref,z.right,fun j hj => (lo j hj).trans (z.low j hj)⟩


theorem Stage.force (w : Stage X C G d) (hi : i ≤ G.root)
    (b : Boundary X i) : Fits X C i := by
  rcases b with ⟨_,_,o⟩|⟨r,hr,hp,he,o⟩
  · by_cases eq : X=C
    · exact .inl eq
    exact False.elim ((w.ant eq).fail_order hi o)
  exact .inr ⟨r,w.force_row hi hr hp he o⟩

theorem Pivot.force (w : Pivot P X C G d) (hi : i ≤ G.root)
    (b : Screen P i t) (ht : X.n ≤ t) (hu : t ≤ P.n) :
    t = X.n ∧ Fits X C i := by
  obtain ⟨prev,atEnd⟩ := b (Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le w.anchor ht))
  rcases Nat.eq_or_lt_of_le ht with eq|lt
  · subst t
    rw [w.beginX.take_eq] at atEnd
    exact ⟨rfl,w.toStage.force hi atEnd⟩
  have p := Pre.pull w.beginX (((P.take t).take_pre _).trans (P.take_pre t) :
    Pre (P.take t).drop P) (by rw [take_n,take_n];omega)
  exact False.elim (w.fail_order hi (prev.pre p))

end BM.Table
