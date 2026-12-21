import ParenElection
/-!
The local winner can be raised to the first escaping cell.
The increase is a genuine descent in the opposite direction,
so the comparison survives changes to the prefix.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Band.cap (w : Band P n t m) (c : Crown P x s t) (nx : n≤x)
    (hi : 1<s) (le : s≤m) (near : Chain P s (P.p x (s-1)) t) :
    Band (P.capAt x s t) n t m := by
  refine ⟨c.plain w.ord near,w.pos,w.before,by rw [c.n];exact nx,
    by rw [c.n];have := w.width;have := c.le;omega,?_,?_⟩
  · intro i ni ix;rw [c.n] at ix
    rw [c.underCap ix hi];exact w.first ni (Nat.le_trans ix c.le)
  intro i r ni ix hr
  rw [c.n] at ix
  rcases Nat.eq_or_lt_of_le ix with e|l
  · subst i
    rcases Nat.lt_trichotomy r s with f|f|f
    · rw [c.beforeRow f];exact w.outer ni c.le hr
    · subst r;rw [c.hit];exact fun _ => .of_le (Nat.le_refl _) le
    rw [c.above f];exact fun _ => .zero _ _ _
  rw [c.prior l];exact w.outer ni (Nat.le_trans ix c.le) hr

variable [R : Rank h]
namespace Piece

theorem localNear (w : Piece P m t u i j d y z s) :
    Chain (P.bough u i d j) s ((P.bough u i d j).p (z+P.offset u i d) (s-1)) i := by
  have l : 0<s-1 := by have := w.tall;omega
  have q := w.graft.forward (by omega : 0<s) w.nearZ
    (Nat.lt_of_lt_of_le (P.lt (by have := w.dz;have := w.arm.gt;omega) _) w.zj)
    (w.safe w.dz w.zn l) (.inr (.inl rfl)) (by have := w.sm;omega)
  rw [squash_mid (Nat.le_refl _) w.arm.gt] at q
  rw [w.read w.dz w.zj l];exact q

theorem localCrown (w : Piece P m t u i j d y z s) :
    Crown (P.bough u i d j) (z+P.offset u i d) s i := by
  have q : (P.bough u i d j).Marked := w.graft.band.mp
  have l : z+P.offset u i d≤(P.bough u i d j).n := Nat.add_le_add_right w.zj _
  refine ⟨q,w.ip,by have := w.dz;have := w.arm.gt;omega,l,
    by have := w.tall;omega,w.sh,.step ?_⟩
  exact q.mono (Nat.le_trans (Table.le _ _ _) l) w.localNear (Nat.sub_le _ _)

theorem localBand (w : Piece P m t u i j d y z s) :
    Band (P.segmentCap u i j d z s) (d+P.offset u i d) i m :=
  w.graft.band.cap w.localCrown (Nat.add_le_add_right w.dz _) w.tall w.sm w.localNear

theorem prunedCrown (w : Piece P m t u i j d y z s) :
    Crown (P.bough u i d j) (y+P.offset u i d) m i := by
  have q : (P.bough u i d j).Marked := w.graft.band.mp
  have l : y+P.offset u i d≤(P.bough u i d j).n := Nat.add_le_add_right w.yj _
  refine ⟨q,w.ip,by have := w.dy;have := w.arm.gt;omega,l,w.row,w.height,.step ?_⟩
  exact q.mono (Nat.le_trans (Table.le _ _ _) l) (w.near w.dy w.yj w.nearEnd) (Nat.sub_le _ _)

theorem localDiff (w : Piece P m t u i j d y z s) (lt : s<m) :
    Diff (P.segmentCap u i j d y m) (P.segmentCap u i j d z s) (z+P.offset u i d) s := by
  obtain ⟨ly,a,_⟩ := w.power lt
  have p := w.prunedCrown
  have c := w.localCrown
  have l : z+P.offset u i d < y+P.offset u i d := by omega
  unfold segmentCap
  refine ⟨by have := a.ep;omega,by rw [p.n];omega,by rw [c.n];omega,?_,?_,?_⟩
  · intro x hx r;rw [p.prior (by omega : x<y+P.offset u i d),c.prior hx]
  · intro r hr;rw [p.prior l,c.beforeRow hr]
  rw [p.prior l,c.hit,w.read w.dz w.zj a.rowPos,squash_lt w.arm.gt a.small]
  exact a.small

theorem localPre (w : Piece P m t u i j d y z s) :
    (P.segmentCap u i j d z s).take (d+P.offset u i d-1) =
      (P.segmentCap u i j d y m).take (d+P.offset u i d-1) := by
  have := w.dz;have := w.dy;have := w.arm.gt
  unfold segmentCap
  rw [w.localCrown.earlier (by omega : d+P.offset u i d-1<z+P.offset u i d),
    w.prunedCrown.earlier (by omega : d+P.offset u i d-1<y+P.offset u i d)]

theorem localDesc (w : Piece P m t u i j d y z s) :
    Desc (P.segmentCap u i j d z s) (P.segmentCap u i j d y m) := by
  rcases Nat.eq_or_lt_of_le w.sm with e|l
  · rw [(w.rise e).1,e];exact .refl _
  have b := w.localBand
  have f := w.fair (w.power l).2.2
  have q := Target.reaches b f (u:=i) ⟨f.toBand,f.before,.refl _⟩
      (w.localDiff l).lex.asymm w.localPre
  rwa [repin_self,repin_self] at q

end Piece
end BM.Table
