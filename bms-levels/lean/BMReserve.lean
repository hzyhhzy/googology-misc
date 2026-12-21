import BMAlignedPump
/-! Supplying a copy of a generator after a long initial part of an
approximant. The genuine descent used for the second copy stays at
the original addresses, before any changes of background. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure Reserve (P G : Table h) (t : Nat) : Prop where
  tree : Twig P t
  extra : t+1 < P.n ∨ 1 < P.top
  original : ∃ X Y u f, Rebase X P u t f ∧ Rebase Y G u t f ∧
    X.take u = Y.take u ∧ X.Marked ∧
    (Rank h → ∀ j, Y.n ≤ j → Desc (X.expand j) Y)

theorem Reserve.slide (w : Reserve P G t) (p : Slide P U u d m)
    (g : Slide G V u d m) (ht : u ≤ t) : Reserve U V (t+d) := by
  have hi := w.tree.pos
  obtain ⟨X,Y,v,f,e,b,old,o,descend⟩ := w.original
  refine ⟨w.tree.rebase ((Rebase.id _ (Nat.le_of_lt hi)).slide p ht),?_,
    X,Y,v,_,e.slide p ht,b.slide g ht,old,o,descend⟩
  rw [p.len,p.top (by omega)]
  have := w.extra;omega

theorem Reserve.double [R : Rank h] (w : Reserve P G t) (mp : P.Marked)
    (l : P.Live) (mg : G.Marked) (ht : t < G.n) (bg : G.take t = P.take t)
    (k : Nat) : ∃ C, Pre (P.expand k) C ∧ Pre (G.take t) C ∧ C.Marked ∧ C.insert G t ≺ʳ P := by
  obtain ⟨X,Y,u,f,b,e,old,o,descend⟩ := w.original
  let j := k+Y.n+1
  let C := P.expand j
  have hj : 0 < j := Nat.succ_pos _
  have hi := w.tree.pos
  have hp : P.n ≤ C.n := l.longer hj
  have ht' : t ≤ C.n := by omega
  have c : Pre (G.take t) C := by
    rw [bg,←take_expand hi j]
    exact C.take_pre _
  have mc : C.Marked := mp.expand j
  refine ⟨C,P.expand_pre (by unfold j;omega),c,mc,?_⟩
  have wk := insert_slot c (Nat.le_of_lt ht)
  have wd := insert_slot (C.take_pre t) ht'
  have mk := insert_marked c (Nat.le_of_lt ht) mc mg
  have md := insert_marked (C.take_pre t) ht' mc mc
  have ny : u < X.n := by have := b.length;omega
  have desc := descend R j (by unfold j;omega)
  have pre : Emb ((C.insert G t).take C.n) (C.insert C t) id := by
    rw [front_self]
    exact Emb.initial (C.insert_pre _ _)
  obtain ⟨F,hF,hf⟩ := b.step_fit ny mp j
  have up := hF.comp wd.back.toEmb
  apply Weak.thenBelow _ (w.tree.twice mp l w.extra hj)
  apply (e.comp wk.back).cover_desc (o.expand _) mk md
    (by rw [take_expand ny,old]) (by have := X.drop_le j;omega) desc pre up
  · intro i hv
    simp only [Function.comp_apply,id_eq,hf i (by omega)]
  intro _
  dsimp only [Function.comp_apply,id_eq]
  rw [hf _ ny,b.index (by omega : 0 < 1) ny,move_self]
  omega

theorem Reserve.restore [R : Rank h] (w : Reserve P G t) (mp : P.Marked)
    (lp : P.Live) (mg : G.Marked) (l : G.Live) (ht : t < G.n) (u : G.root ≤ t)
    (bg : G.take t = P.take t)
    (slide : Slide (P.expand k) X G.root (d*G.w) G.top)
    (prev : X.take (G.root+d*G.w) = (G.pump d).take (G.root+d*G.w)) : X ≺ʳ P := by
  obtain ⟨C,c,z,mc,low⟩ := w.double mp lp mg ht bg k
  have w1 := insert_slot z (Nat.le_of_lt ht)
  have m1 := insert_marked z (Nat.le_of_lt ht) mc mg
  obtain ⟨_,up⟩ := w1.restore_copies l ht u m1 slide prev (c.trans (C.insert_pre _ _))
  have l1 := (w1.controller l ht u).2.2
  exact ((up.rank (m1.pump l1 _)).trans (l1.pump_eq _).1).thenBelow low

end BM.Table
