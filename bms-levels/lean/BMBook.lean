import BMForce
/-! Proof-only records for each column of the reference iteration. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure Node (P : Table h) (e f : Nat → Nat) (i : Nat) : Prop where
  pos : 0 < i
  rows : 2 ≤ e i
  region : Region P i (f i)
  cap : P.Capped i (e i) (f i)
  screen : Screen P i (f i)
  safe : ∀ ⦃r y⦄, 0 < r → r+1 < e i → Pair P r i y → Protected P f r i y

structure Book (P : Table h) (e f : Nat → Nat) : Prop where
  ord : P.Ordinary
  node : ∀ ⦃i⦄, 0 < i → i ≤ P.n → Node P e f i

variable {e : Nat → Nat}

theorem Node.le (w : Node P e f i) : i ≤ P.n := Nat.le_trans w.region.base w.region.le

theorem Prepared.book (z : P.Prepared) : Book P (fun i => max 2 (P.incoming i)) id := by
  refine ⟨z.ordinary,?_⟩
  intro i hi hu
  refine ⟨hi,Nat.le_max_left _ _,.self hu,?_,fun h => False.elim (Nat.lt_irrefl _ h),?_⟩
  · intro j r _ _ hr h
    have c := incoming_hi hi (by omega : 0 < r) h;omega
  intro r y hr he p
  have h : r+1 < P.incoming i := by omega
  exact .terminal (z.sheltered hi hr h p) (p.ancestor z.ordinary.marked hr)

theorem Node.force (z : Node P e f i) (w : Pivot P X C G d)
    (hi : i ≤ G.root) (ht : X.n ≤ f i) : f i = X.n ∧ Fits X C i :=
  w.force hi z.screen ht z.region.le


theorem Node.limit (z : Node P e f G.root) (w : Pivot P X C G d)
    (hs : 1 < G.top) : e G.root ≤ G.top := by
  have p := w.conflict.1
  have pp := p.pre w.beginX
  by_cases h : G.top < e G.root
  · have low := (z.safe (by omega) (by omega) pp).ok w.original.marked pp
    exact False.elim (w.conflict.2 (low.pre w.beginX (Nat.le_of_lt p.lt) p.le))
  omega

theorem Book.at_root (z : Book P e f) (w : Pivot P X C G d) : Node P e f G.root :=
  z.node w.live.pos (Nat.le_trans (Nat.le_of_lt w.anchor) w.beginX.le)

structure Reference (P X Z C G : Table h) (d : Nat) : Prop extends Action P X Z C G d where
  choose : G.root+d*G.w < C.n → Selected X Z C G.root

theorem Reference.noSlip (w : Reference P X Z C G d) (body : G.root+d*G.w < X.n) :
    ¬Z.Slips G.root (G.root+d*G.w) G.top := by
  rw [w.n] at body
  exact (w.z.externalFit body (w.choose body).fits).1

theorem Reference.noActive (w : Reference P X Z C G d) (z : Node P e f i)
    (hi : i ≤ G.root) (ht : X.n ≤ f i) : ¬P.Active X Z G d := by
  obtain ⟨eq,fit⟩ := z.force w.toPivot hi ht
  have act : Z = X := by
    rcases Nat.eq_or_lt_of_le w.left with h|h
    · exact w.actual h.symm
    exact (w.choose h).now (fit.mono hi)
  rintro (ne|⟨body,slip⟩|⟨hn,cont⟩)
  · contradiction
  · exact w.noSlip body slip
  have b := w.cut
  exact z.region.stop (by omega) hn (Nat.lt_of_le_of_lt hi b.gt)
    (by rw [eq];exact b.path.le) (b.cont w.original hn cont)

theorem Reference.after (w : Reference P X Z C G d) (z : Node P e f i)
    (hi : i ≤ G.root) : f i ≤ P.retain X Z G d := by
  rcases Nat.lt_or_ge (f i) X.n with lt|ge
  · by_cases a : P.Active X Z G d
    · rw [retain,if_pos a]
      exact Nat.le_sub_one_of_lt (Nat.lt_of_not_ge fun le =>
        z.region.stop lt w.beginX.le (Nat.lt_of_le_of_lt hi w.cut.gt) le w.cut.path)
    rw [retain,if_neg a];omega
  rw [retain,if_neg (w.noActive z hi ge),(z.force w.toPivot hi ge).1];omega

theorem Reference.authorized (w : Reference P X Z C G d) (book : Book P e f) :
    Adjusted P (P.edited X Z G d) X Z C G d := by
  have z := book.at_root w.toPivot
  have hi := w.after z (Nat.le_refl _)
  have hs := z.limit w.toPivot w.highRow
  apply w.rewrite
  exact fun _ _ hj hy hr => z.cap (Nat.lt_of_le_of_lt hi hj) hy (Nat.lt_of_le_of_lt hs hr)

end BM.Table
