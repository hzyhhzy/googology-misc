import ParenDeepEarly
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

theorem Piece.deepUpper (p : Piece P m t u i P.n d y z s) (w : Context P X m t u i)
    (tu : t<u) (hit : P.p (P.child u P.n) (m+1)=u) (used : UsesAfter X u i P.n)
    (v : Replacement P A m u i) (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i) :
    X ≼ʳ X.stitch A P.n := by
  have j := w.change v
  have my := w.marked v
  have q := X.stitch_pre A P.n
  obtain ⟨a,n,ua,ai,r,k⟩ := (j.uses used).receipt my j.flip.detached.wall
  have i0 := j.right
  have cp : CopyAt A a 1 :=
    ⟨v.my,r.pos,by omega,r.row,by have := p.high;have := p.height;omega⟩
  by_cases late : P.child u P.n<a
  · exact (p.reinforced w v cp.pre cp.mark (p.lateBound w.ui tu v slot cp late ai)).trans
      (r.insert q cp my k).1
  have hh : m+1≤h := by
    apply Nat.le_of_not_gt;intro l;rw [P.above l] at hit;have := p.up;omega
  have vi : P.child u P.n<i := by
    have c := p.ground.gap p.src w.ui
    have e := p.mp.row_le p.src.2.1.le (by omega : m≤m+1)
    have l := p.src.2.2
    have ne : P.child u P.n≠i := by intro h;rw [h] at hit;omega
    omega
  have u0 : u≤A.n := by omega
  have c := w.live
  have z0 := cp.givesBud ua (Nat.le_of_not_gt late) (by omega) (Nat.succ_pos m) hh
    (by rw [←v.before.eq (by rw [c.n];omega : P.child u P.n≤(P.capAt i m u).n),
      c.prior vi,hit])
  exact (p.reinforced w v (A.bud_pre _ _) z0.mx (p.earlyBound w.ui tu v slot hh)).trans
    (r.supply q cp my k (A.bud_pre _ _) z0).1

theorem Piece.deepRank (p : Piece P m t u i P.n d y z s) (w : Context P X m t u i)
    (tu : t<u) (hit : P.p (P.child u P.n) (m+1)=u) (used : UsesAfter X u i P.n) :
    let Y := X.stitch (P.prolong m t u d z s (P.capAt i m u)) P.n
    X ≈ʳ Y ∧ Y.Marked :=
  ⟨⟨p.deepUpper w tu hit used (p.replacement w.ui) (p.prolongSlot w.ui),
    p.longBound w (.inl used)⟩,w.marked (p.replacement w.ui)⟩

end BM.Table
