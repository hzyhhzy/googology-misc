import ParenFirstSound
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Projection.line (w : Projection Z U C G d) (y0 : G.root<y) (n : y≤U.n) :
    G.root≤U.p y 1 := by
  rcases Nat.eq_or_lt_of_le n with eq|l
  · subst y
    have g := w.base.fromAnchor.path
    rw [Nat.sub_add_cancel w.live.pos,←w.pastQ.len] at g
    have first := (g.next (Nat.ne_of_gt y0)).le
    rcases w.aboveQ with e|e
    · rw [←e] at first;exact first
    obtain ⟨r,h⟩ := w.pastQ.flip.diff e
    rw [←w.pastQ.len] at h
    rcases Nat.eq_or_lt_of_le h.rpos with u|u
    · rw [←u] at h;exact Nat.le_trans first (Nat.le_of_lt h.lt)
    rw [←h.rows _ u];exact first
  rw [w.leading l]
  exact w.live.inside w.std.ordinary y0 (Nat.le_trans n w.extent.2.1)

/-- The output prefix is either ordinary, or is the exact
projection of the actual marked prefix. -/
structure ProjectLocal (P : Table h) (x : Nat) (U G : Table h) (d : Nat) : Prop where
  sound : FirstSound U
  kind : U.Ordinary ∨ Slide U (P.take x) G.root (d*G.w) G.top

theorem Stage.chooseStage (w : Stage Y C G d) : Stage (Y.selectColumn C G d) C G d := by
  unfold selectColumn
  split
  · exact w
  exact (external_correct w.steps _).stage w

theorem Journey.localQ (w : Journey P x Y Z C G d f) :
    ProjectLocal P x (Z.quotient G d) G d := by
  by_cases e : Z=Y.selectColumn C G d
  · rw [e]
    have o := w.stage.chooseStage.proper
    exact ⟨o.firstSound,.inl o⟩
  have z : Z=P.take x := by
    rw [w.choice,selectMarked] at e ⊢
    split at e <;> rename_i g
    · rw [if_pos g]
    exact False.elim (e rfl)
  rcases w.pilot.mode with ⟨g,_⟩|⟨_,g⟩
  · exact ⟨g.proper.firstSound,.inl g.proper⟩
  exact ⟨g.firstSound,.inr (by rw [←z];exact g.slide)⟩

theorem GateSource.rowLocal (w : GateSource P x Y C G d) (hs : G.top=1) :
    ProjectLocal P x (P.rowFront x G d) G d :=
  ⟨w.rowSound hs,.inr (w.rowCritical hs).left⟩

theorem HighTest.take (w : HighTest P i k x) (n : x≤P.n) :
    HighTest (P.take x) i k (P.take x).n := by
  have e : (P.take x).n=x := Nat.min_eq_left n
  rw [e]
  intro y r iy yx hr g l c
  rw [P.take_p (Nat.le_refl _)] at g l ⊢
  rw [P.take_p (Nat.le_of_lt yx)]
  exact w iy yx hr g l (c.pre (P.take_pre _) (Nat.le_of_eq e.symm))

theorem ProjectLocal.test (v : ProjectLocal P x U G d) (w : GateSource P x Y C G d)
    (old : HighTest P i k x) : HighTest U i k U.n := by
  rcases v.kind with o|slide
  · exact (o.calm (Nat.le_refl _) 0).test.relax (Nat.zero_le _) (Nat.zero_le _)
  have t := w.anchor
  have g := w.before t
  have hc : Calm (P.take x) 0 G.root :=
    (g.ordinary.calm (by rw [take_n];have := w.le;omega : G.root≤(P.take G.root).n) _).pre
      (take_pre_of_le P (Nat.le_of_lt t)) (by rw [take_n];have := w.le;omega)
  exact slide.test (old.take w.le) hc

end BM.Table
