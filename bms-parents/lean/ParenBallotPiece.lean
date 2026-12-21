import ParenBallot
/-!
Every computed piece provides a candidate. The candidate
remains equivalent to the uncontracted tree when the anchor
is restored and the prefix is enlarged.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

variable [R : Rank h]
namespace Piece

theorem limbOld (w : Piece P m t u i j d y z s) (hx : x<P.n) (r : Nat) :
    (P.limb m t d z s).p x r=P.p x r :=
  w.commonTree.old (by have := w.dn;omega) r

theorem target (w : Piece P m t u i j d y z s) :
    Target (P.limb m t d z s) P.n t m u :=
  ⟨w.limbFair.toBand,w.length,w.link.same fun _ _ hi =>
    w.limbOld (Nat.lt_of_le_of_lt hi w.length) _⟩

theorem capBallot (w : Piece P m t u i j d y z s)
    (a : Bloom (P.limb m t d z s) P.n t m x) :
    Ballot P ((P.limb m t d z s).capAt x m t) m t u := by
  have c := a.crown
  have b := a.lo
  have p := w.length
  refine ⟨w.toRoute,a.band,?_,?_,?_,.inl ⟨c.top,c.root⟩⟩
  · rw [c.earlier (by omega : P.n-1<x)]
    exact take_same _ (by have := a.up;omega) (by omega) (fun _ hi => w.limbOld (by omega))
  · rw [c.underCap b w.high,w.stemAt]
  intro v nv vu;rw [c.n] at vu
  rw [c.underCap vu w.high];exact w.limbChild nv (Nat.le_trans vu a.up)

theorem powerCandidate (w : Piece P m t u i j d y z s) (lt : s<m) :
    Candidate P ((P.limb m t d z s).bud P.n 1) m t u := by
  have a := w.commonPower lt
  have c := a.bud
  have b := a.start
  have p := w.length
  have e := (P.limb m t d z s).bud_pre P.n 1
  refine ⟨⟨w.toRoute,a.band,?_,?_,?_,.inr ⟨c.top,c.root⟩⟩,a.fair⟩
  · exact take_same _ (by have := e.le;omega) (by omega) (fun _ hi r => by
      rw [←e.eq (by omega),w.limbOld (by omega)])
  · rw [←e.eq b,w.stemAt]
  intro v nv vu
  rw [bud_n] at vu
  rcases Nat.eq_or_lt_of_le vu with eq|l
  · rw [eq,c.hit (by omega) (by omega)];omega
  rw [←e.eq (by omega : v≤(P.limb m t d z s).n)]
  exact w.limbChild nv (by omega)

theorem rawBallot (w : Piece P m t u i j d y z s) :
    Ballot P (P.raw m t d z s) m t u := by
  unfold raw branchTip
  dsimp
  rcases Nat.eq_or_lt_of_le w.sm with eq|l
  · rw [if_pos eq,if_pos eq]
    exact w.capBallot (w.commonBloom eq)
  rw [if_neg (Nat.ne_of_lt l),if_neg (Nat.ne_of_lt l)]
  exact (w.powerCandidate l).toBallot

theorem result (w : Piece P m t u i j d y z s) :
    Candidate P (P.reduced m t d z s) m t u ∧
    Tucked ((P.raw m t d z s).repin P.n t u) ((P.reduced m t d z s).repin P.n t u) (P.n-1) := by
  unfold reduced raw branchTip;dsimp
  rcases Nat.eq_or_lt_of_le w.sm with eq|l
  · simp only [if_pos eq]
    have f := (w.commonBloom eq).contract w.target
    exact ⟨⟨w.capBallot f.point,f.fair⟩,f.short⟩
  simp only [if_neg (Nat.ne_of_lt l)]
  have q := w.powerCandidate l
  exact ⟨q,Tucked.refl q.trunk.mx (by rw [repin_n];have := q.band.start;have := w.length;omega)⟩

theorem selected (w : Piece P m t u i j d y z s) :
    Candidate P (P.reduced m t d z s) m t u := w.result.1

theorem tucked (w : Piece P m t u i j d y z s) :
    Tucked ((P.raw m t d z s).repin P.n t u) ((P.reduced m t d z s).repin P.n t u)
      (P.n-1) := w.result.2

end Piece
end BM.Table
