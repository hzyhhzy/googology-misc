import ParenTwinView
/-!
Facts common to ordinary and marked projections. The critical
quotient provides the strict change at the last projected column.
All preceding columns come directly from the original prefix.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

structure Projection (Z U C G : Table h) (d : Nat) : Prop extends Orbit C G d where
  mark : Z.Marked
  down : Fall Z C
  fresh : U.Marked
  pastQ : Common U (C.quotient G d)
  aboveQ : U=C.quotient G d ∨ C.quotient G d ≺ₗ U
  fix : ∀ ⦃i r⦄, Safe G.root G.top r i → U.p i r = Z.p i r
  image : Image U Z G.root G.top (move G.root (d*G.w))

theorem Stage.view (w : Stage Z C G d) : Projection Z (Z.quotient G d) C G d := by
  refine ⟨w.toOrbit,w.input.marked,w.steps,w.proper.marked,w.qfall.common,?_,?_,w.image⟩
  · by_cases h : Z.quotient G d = C.quotient G d
    · exact .inl h
    exact .inr (w.qfall.desc.lex h)
  intro i r hi
  exact w.common hi.le (fun eq => hi.limit (by rw [eq];exact w.live.pos) eq)

namespace Projection

theorem n (w : Projection Z U C G d) : Z.n=C.n := w.down.common.len
theorem anchor (w : Projection Z U C G d) : G.root < Z.n := by
  rw [w.n];exact Nat.lt_of_lt_of_le w.lt w.left
theorem width (w : Projection Z U C G d) : U.n=Z.n-d*G.w := by
  rw [w.pastQ.len,w.base.width,w.n]
theorem extent (w : Projection Z U C G d) :
    G.root ≤ U.n ∧ U.n ≤ G.n ∧ U.n < Z.n := by
  rw [w.pastQ.len,w.n];exact w.base.extent
theorem past (w : Projection Z U C G d) (hi : i < U.n) (r : Nat) :
    U.p i r = Z.p i r := by
  rw [w.pastQ.past hi,w.base.past (by rw [←w.pastQ.len];omega : i < (C.quotient G d).n),
    w.down.old (Nat.lt_trans hi w.extent.2.2)]
theorem prior (w : Projection Z U C G d) (hi : i < G.n) (r : Nat) : Z.p i r = G.p i r := by
  rw [←w.down.old (by rw [w.n];have := w.le;have := w.left;omega : i < Z.n),w.old hi]
theorem prev (w : Projection Z U C G d) (hi : i < Z.n) (r : Nat) : Z.p i r = (G.pump d).p i r := by
  rw [←w.down.old hi,w.track (by rw [←w.n];exact hi : i < C.n)]
theorem leading (w : Projection Z U C G d) (hi : i < U.n) (r : Nat) : U.p i r = G.p i r :=
  (w.past hi _).trans (w.prior (Nat.lt_of_lt_of_le hi w.extent.2.1) _)

theorem raised (w : Projection Z U C G d) : ∃ r, Diff Z U U.n r := by
  obtain ⟨r,e⟩ := w.base.raised
  have l := w.pastQ.len
  have b := w.extent.2.2
  have u : Diff Z (C.quotient G d) U.n r := by
    rw [←l] at e
    refine ⟨e.pos,Nat.le_of_lt b,e.right,
      fun i hi s => (w.down.old (Nat.lt_trans hi b) s).symm.trans (e.cols i hi s),?_,?_⟩
    · intro i h;rw [←w.down.old b];exact e.rows _ h
    rw [←w.down.old b];exact e.lt
  rcases w.aboveQ with h|h
  · rw [←h] at u;exact ⟨_,u⟩
  obtain ⟨i,d⟩ := w.pastQ.flip.diff h
  rw [←l] at d
  exact ⟨_,u.aligned d⟩

theorem above (w : Projection Z U C G d) : U=G ∨ G ≺ₗ U := by
  rcases w.aboveQ with eq|lt
  · rw [eq];exact w.base.above
  exact .inr (w.base.above.elim (fun e => e ▸ lt) (fun e => e.trans lt))

theorem reaches [R : Rank h] (w : Projection Z U C G d) : Desc U G := by
  rcases w.above with eq|lt
  · rw [eq];exact .refl _
  exact w.fresh.reaches w.std lt.asymm

theorem common (w : Projection Z U C G d) : SameLow (G.take G.root) (U.take G.root) G.top := by
  have n := w.extent.1
  have hg := w.live.lt
  have a : (G.take G.root).n = G.root := Nat.min_eq_left (Nat.le_of_lt hg)
  have b : (U.take G.root).n = G.root := Nat.min_eq_left n
  refine ⟨⟨a.trans b.symm,?_⟩,?_⟩
  · intro i hi r
    rw [a] at hi
    rw [G.take_p (Nat.le_of_lt hi),U.take_p (Nat.le_of_lt hi),w.leading (by omega : i < U.n)]
  intro r hr
  rw [a,b,U.take_p (Nat.le_refl _),G.take_p (Nat.le_refl _),
    w.fix (.of_le (Nat.le_refl _) hr),w.prior hg]

theorem liveQ (w : Projection Z U C G d) : U.Live := by
  obtain ⟨_,e⟩ := w.raised
  exact e.live

theorem screen (w : Projection Z U C G d) (pre : Pre U Q) (f : Fits U (C.quotient G d) i) :
    Screen Q i U.n := by
  intro _
  rw [pre.take_eq]
  have l := w.base.qlive
  have ok := w.lower_ok
  have old : U.drop = (C.quotient G d).lower.drop := by rw [l.lower_drop,w.pastQ.drop]
  rw [old]
  exact ⟨(ok.take _).good.order.raise (Nat.zero_le _),
    f.screen w.pastQ l (ok.good.order.raise (Nat.zero_le _))⟩

end Projection
end BM.Table
