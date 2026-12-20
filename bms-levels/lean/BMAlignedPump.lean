import BMSlideTurn
/-! Lift a cover through repeated turns while retaining both the original
addresses and the images of the moving controller and root. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Emb.pump (e : Emb P Q f) (hp : P.Live) (he : f P.n = Q.n)
    (ht : P.top = Q.top) (hu : f P.root = Q.root) (hm : Q.Marked) (k : Nat) :
    ∃ g, Emb (P.pump k) (Q.pump k) g ∧ g (P.pump k).n = (Q.pump k).n ∧
      g (P.pump k).root = (Q.pump k).root ∧ ∀ i, i ≤ P.n → g i = f i := by
  have hq := e.live hp he
  induction k with
  | zero => exact ⟨f,e,he,hu,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨g,b,n,u,old⟩ := ih
    obtain ⟨ec,hc,rc⟩ := b.turn (hp.pump k) n
      (by rw [hp.pump_top,hq.pump_top,ht]) u (hm.pump hq k)
    refine ⟨_,ec,hc,rc,?_⟩
    intro i hi
    exact (b.extend_same (hp.pump k) n u (by rw [hp.pump_n];omega)).trans (old _ hi)

theorem Slot.controller (w : Slot Q P a h b a) (l : P.Live) (e : a < P.n) (u : P.root ≤ a) :
    Q.top = P.top ∧ Q.root = P.root ∧ Q.Live := by
  have r := w.back.root_eq e l
  rw [move_lt (by omega : P.root < a+1)] at r
  exact ⟨w.back.top_eq e,r.symm,w.back.live l (w.back.last e)⟩

theorem Slot.copy_cover (w : Slot Q P a h b a) (l : P.Live)
    (e : a < P.n) (u : P.root ≤ a) (mq : Q.Marked) (k : Nat) :
    ∃ f, Emb (P.pump k) (Q.pump k) f ∧
      f (P.root + k*P.w) = P.root + k*Q.w ∧ ∀ i, i ≤ a → f i = i := by
  obtain ⟨t,r,g⟩ := w.controller l e u
  obtain ⟨f,up,_,endR,old⟩ := w.back.toEmb.pump l (w.back.last e)
    t.symm (w.back.root_eq e l) mq k
  rw [l.pump_root,g.pump_root,r] at endR
  exact ⟨f,up,endR,fun _ hi => (old _ (by omega)).trans (move_lt (by omega) _)⟩

theorem Slot.restore_copies (w : Slot Q G a h b a) (l : G.Live)
    (e : a < G.n) (u : G.root ≤ a) (mq : Q.Marked)
    (slide : Slide P X G.root (d*G.w) G.top)
    (prev : X.take (G.root+d*G.w) = (G.pump d).take (G.root+d*G.w))
    (early : Pre P Q) :
    ∃ f, Emb X (Q.pump d) f := by
  obtain ⟨g,up,v,old⟩ := w.copy_cover l e u mq d
  obtain ⟨t,r,gq⟩ := w.controller l e u
  have tip := gq.slide_pump mq d
  rw [r,t] at tip
  have bg : Emb (X.take (G.root+d*G.w)) (Q.pump d) g := by
    rw [prev]
    exact up.pre ((G.pump d).take_pre _)
  refine ⟨_,slide.rebase.combine bg (tip.emb.pre early) ?_ ?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with he|lt
    · subst i
      rw [move_self,move_self,v]
    rw [move_lt lt,move_lt lt,old _ (by omega)]
  intro _
  rw [v,move_ge (Nat.le_succ _)]
  omega

end BM.Table
