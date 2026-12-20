import BMHeadHat
/-! End the last period on the real seam rather than the cap. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Head.last_high (w : Head X P G d) (hr : G.top ≤ r) :
    X.lower.p X.n r = P.lower.p P.n r := by
  rw [w.active.lower_last,w.pos.lower_last,seam,seam,w.top,w.root,w.upper hr,
    w.old (Nat.le_of_lt w.pos.lt) (by have := w.pos.lt;omega)]

theorem Head.last_low (w : Head X P G d) (hr : r < G.top) :
    X.lower.p X.n r = (G.pump d).p X.n r := by
  rw [w.active.lower_last,seam,w.top,if_pos (Nat.lt_trans hr w.high),w.terminal hr]

theorem Head.last (w : Head X P G d) (hj : 0 < j) (eq : Q.root = G.root)
    (pre : Pre (P.expand j) Q) (c : HatCover G Q (j*P.w) (move G.root (j*P.w))) :
    ∃ f, Emb X.lower (Q.pump d) f ∧ f X.n = (Q.pump d).root ∧
      ∀ i, i < G.root → f i = i := by
  obtain ⟨g,h,old⟩ := c.pump d
  let f := fun i => if i < X.n then g i else (Q.pump d).root
  have e : X.n = (G.pump d).root := by rw [w.live.pump_root,w.endX]
  have left := w.left
  have f1 : ∀ i, i < X.n → f i = g i := fun _ hi => if_pos hi
  have f2 : f X.n = (Q.pump d).root := if_neg (Nat.lt_irrefl _)
  have f3 : ∀ i, i < G.root → f i = i := fun i hi =>
    (f1 _ (Nat.lt_trans hi left)).trans ((old i hi).trans (move_lt hi _))
  have g1 : X.n < (G.pump d).n := by rw [e];exact h.left.lt
  refine ⟨f,⟨f3 0 w.live.pos,by rw [w.active.lower_n,f2];exact Nat.le_of_lt h.right.lt,?_,?_⟩,f2,f3⟩
  · intro i j hi hu
    rw [w.active.lower_n] at hu
    rw [f1 i (by omega)]
    rcases Nat.eq_or_lt_of_le hu with eq|lt
    · rw [eq,f2]
      exact h.early (by omega)
    rw [f1 j lt];exact h.mono hi (by omega)
  intro i hi r hr
  rw [w.active.lower_n] at hi
  rcases Nat.eq_or_lt_of_le hi with he|lt
  · subst i
    rw [f2]
    rcases Nat.lt_or_ge r G.top with lo|ge
    · rw [w.last_low lo,f1 _ ((G.pump d).lt w.active.npos r),e]
      exact h.real hr (by rw [w.live.pump_top];omega)
    have lower := (w.pos.lower_pre hj).trans pre
    have z : P.lower.p P.n r < G.root := by rw [←w.len];exact P.lower.lt w.pos.npos _
    rw [w.last_high ge,f3 _ z,lower.eq (by rw [w.pos.lower_n];omega : P.n ≤ P.lower.n),w.len,
      ←eq]
    apply Chain.step
    rw [c.right.pump_root,c.right.pump_head d _ (by rw [c.top];exact ge)]
    exact .refl _
  rw [lower_old lt,w.orig lt,f1 _ lt,
    f1 _ (Nat.lt_of_le_of_lt ((G.pump d).le _ _) lt)]
  exact h.edge (by omega) hr (by omega)

theorem Head.restore [R : Rank h] (w : Head X P G d) (hj : 0 < j)
    (x : Slide (P.expand j) V G.root (d*G.w) G.top)
    (prev : V.take X.n = X.lower) : V ≺ʳ P := by
  obtain ⟨Q,eq,pre,low,c⟩ := w.lower_hat hj
  obtain ⟨g,up,hg,old⟩ := w.last hj eq pre c
  have e := c.right.slide_pump c.mark d
  rw [eq,c.top] at e
  rw [w.endX,c.right.pump_root,eq] at hg
  have bg : Emb (V.take (G.root+d*G.w)) (Q.pump d) g := by
    rw [←w.endX,prev];exact up
  have fit : Emb V (Q.pump d) (combo G.root (G.root+d*G.w) g (move G.root (d*Q.w))) := by
    apply x.rebase.combine bg (e.emb.pre pre)
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with he|lt
      · subst i;rw [move_self,move_self,hg]
      rw [move_lt lt,move_lt lt,old _ lt]
    intro _
    rw [hg,move_ge (Nat.le_succ _)]
    omega
  exact ((fit.rank (c.mark.pump c.right _)).trans (c.right.pump_eq _).1).thenBelow low

end BM.Table
