import BMBody
/-! A unified executable quotient at the seam or inside a block. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

def quotient (P G : Table h) (d : Nat) :=
  let v := G.root+d*G.w
  if P.n = v then P.raiseAt G.root G.top else P.project G.root v

namespace Stage

theorem front (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    P.quotient G d = P.raiseAt G.root G.top := by
  simp [quotient,w.n,e]

theorem body (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    P.quotient G d = P.project G.root (G.root+d*G.w) := by
  simp [quotient,w.n,Nat.ne_of_gt e]

theorem width (w : Stage P C G d) : (P.quotient G d).n = P.n-d*G.w := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.front h.symm,raise_n,w.n,←h];omega
  rw [w.body h,project_n,Nat.add_sub_cancel_left]

theorem extent (w : Stage P C G d) : G.root ≤ (P.quotient G d).n ∧
    (P.quotient G d).n ≤ G.n ∧ (P.quotient G d).n < P.n := by
  have := w.left
  have := w.right
  have := w.lt
  rw [w.width,w.n];omega

theorem same_width (w : Stage P C G d) : (P.quotient G d).n = (C.quotient G d).n := by
  rw [w.width,w.base.width,w.n]

theorem proper (w : Stage P C G d) : (P.quotient G d).Ordinary := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.front h.symm];exact (w.head_ready h.symm).ordinary
  rw [w.body h];exact (w.deck h).valid

theorem qlive (w : Stage P C G d) : (P.quotient G d).Live := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · unfold Live
    rw [w.front h.symm,(w.head_ready h.symm).top (w.through h.symm).1]
    exact w.active
  rw [w.body h];exact (w.deck h).positive

theorem qfall (w : Stage P C G d) : Fall (P.quotient G d) (C.quotient G d) := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.front h.symm,w.base.front h.symm];exact w.head_fall h.symm
  rw [w.body h,w.base.body h];exact w.body_fall h

theorem past (w : Stage P C G d) (hi : i < (P.quotient G d).n) (r : Nat) :
    (P.quotient G d).p i r = P.p i r := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.front h.symm] at hi ⊢;exact P.raise_past hi _ _
  rw [w.body h] at hi ⊢;exact P.project_past hi _

theorem common (w : Stage P C G d) (hi : i ≤ G.root) (hr : i = G.root → r ≤ G.top) :
    (P.quotient G d).p i r = P.p i r := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.front h.symm];exact P.raise_fixed hi hr
  rw [w.body h];exact P.project_past (Nat.lt_of_le_of_lt hi (w.deck h).past) _

theorem fromAnchor (w : Stage P C G d) : Twig (P.quotient G d) (G.root-1) := by
  have hp := w.live.pos
  have ha := w.extent.1
  refine ⟨by omega,?_⟩
  rw [Nat.sub_add_cancel hp]
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.front h.symm,raise_n];exact .refl _
  exact (Twig.of_chain (Y := P.quotient G d) (t := G.root-1)
    (by omega) (by
      intro i hi hi'
      rw [w.body h] at hi' ⊢
      rcases Nat.eq_or_lt_of_le hi' with eq|lt
      · rw [eq];have := (w.deck h).projects;omega
      have he := (w.body_le)
      rw [P.project_past lt,w.prior (by omega : i < G.n)]
      have := w.live.inside w.std.ordinary (by omega : G.root < i) (by omega)
      omega)).path |>.trans
        (by rw [Nat.sub_add_cancel hp];exact .refl _)

theorem bridge (w : Stage P C G d) :
    Chain (P.quotient G d) (G.top+1) G.root (P.p G.root (G.top+1)) := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.front h.symm];exact w.head_bridge h.symm
  rw [w.body h,←P.project_past (w.deck h).past]
  exact .one _ _ _

theorem raised (w : Stage P C G d) :
    ∃ r, Diff P (P.quotient G d) (P.quotient G d).n r := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · obtain ⟨r,_,f⟩ := w.head_up h.symm
    rw [w.front h.symm,raise_n]
    exact ⟨r,f.pos,Nat.le_of_lt (w.head_ready h.symm).lt,f.right,
      fun j hj s => (w.prior (Nat.lt_trans hj w.live.lt) s).trans (f.cols _ hj _),
      fun s hs => (w.prior w.live.lt _).trans (f.rows _ hs),by rw [w.prior w.live.lt];exact f.lt⟩
  rw [w.body h];exact w.body_up h

theorem above (w : Stage P C G d) :
    P.quotient G d = G ∨ G ≺ₗ P.quotient G d := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · obtain ⟨_,_,f⟩ := w.head_up h.symm
    rw [w.front h.symm]; exact .inr f.lex
  rw [w.body h];exact w.body_ge h

theorem reaches [R : Rank h] (w : Stage P C G d) : Desc (P.quotient G d) G := by
  rcases w.above with eq|lt
  · rw [eq];exact .refl _
  exact w.proper.reaches w.std lt.asymm

theorem conflict (w : Stage P C G d) :
    Pair P (G.top-1) G.root (G.root+d*G.w) ∧
    ¬InOrder P (G.top-1) G.root (G.root+d*G.w) := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [h,←w.n];exact ⟨w.head_pair h.symm,w.head_bad h.symm⟩
  exact ⟨(w.deck h).pair G.top_le,w.body_bad h⟩

end Stage

theorem Orbit.lower_ok (w : Orbit C G d) : (C.quotient G d).lower.Standard := by
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · rw [w.base.front h.symm,w.head_lower h.symm];exact w.std.take _
  rw [w.base.body h];exact w.body_std h

end BM.Table
