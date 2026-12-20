import BMRaised
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

theorem Stage.head_path (w : Stage P C G d) (e : C.n = G.root+d*G.w)
    (hr : r < G.top) : Chain P r P.n G.root := by
  have h := (w.through e).2 r (Nat.le_of_lt hr)
  rw [w.column e] at h
  have z := w.live.pump_ret w.std.marked hr d
  have a := w.lt
  apply Chain.step
  rw [h]
  apply (z.next (by omega)).same
  intro i _ hi
  exact w.prev (Nat.lt_of_le_of_lt hi (by rw [w.n,e];exact (G.pump d).lt (by have := w.live.pos;omega) _)) _

theorem Stage.head_pair (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    Pair P (G.top-1) G.root P.n := by
  have h := w.head_ready e
  have h0 : 0 < G.top := w.live
  refine ⟨by have := G.top_le;omega,h.pos,h.lt,Nat.le_refl _,w.head_path e (by omega),?_⟩
  rw [Nat.sub_add_cancel h0,h.mid]

theorem Stage.head_bad (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    ¬InOrder P (G.top-1) G.root P.n := by
  intro g
  obtain ⟨r,hr,f⟩ := w.head_up e
  have u := w.head_ready e
  have z := g.lead r (by omega) (by
    intro s hs hs'
    have h0 : 0 < G.top := w.live
    rw [w.prior w.live.lt, f.rows _ hs',u.high (by omega : G.top ≤ s)])
  rw [w.prior w.live.lt] at z
  have l := f.lt
  rw [u.high (Nat.le_of_lt hr)] at l
  omega

theorem Stage.head_slide (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    Slide (P.raiseAt G.root G.top) P G.root (d*G.w) G.top := by
  have t := w.head_ready e
  have h : P.n = G.root+d*G.w := w.n.trans e
  refine ⟨w.live.pos,Nat.le_refl _,h,?_,?_,?_,?_⟩
  · intro i r hi
    exact (P.raise_fixed (by omega : i ≤ G.root) (by omega)).symm
  · intro r hr
    rw [t.high hr,h]
  · intro r hr
    rw [←h];exact w.head_path e hr
  intro i hi hi'
  rw [raise_n] at hi';omega

theorem Stage.head_ge [R : Rank h] (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    Desc (P.raiseAt G.root G.top) G := by
  obtain ⟨r,_,z⟩ := w.head_up e
  exact (w.head_ready e).ordinary.reaches w.std z.lex.asymm

end BM.Table
