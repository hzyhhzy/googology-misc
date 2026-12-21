import ParenArena
/-!
Use the maximum candidate in a stored copy. The common
background can be longer than the weak input.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Pre.join (d : Pre X Y) (px : p≤X.n) (e : Emb (X.take p) A f) :
    Pre (A.join X p f) (A.join Y p f) := by
  have b := d.le
  refine ⟨by rw [join_n,join_n];omega,?_⟩
  intro i hi r
  rw [join_n] at hi
  by_cases y : r=0
  · simp only [y,base]
  by_cases j : i≤A.n
  · rw [←(A.join_pre X p f).eq j,←(A.join_pre Y p f).eq j]
  have g := e
  rw [d.small px] at g
  have d0 : 0<i-A.n := by omega
  have l : p+(i-A.n)≤X.n := by omega
  rw [show i=A.n+(i-A.n) by omega,(e.join px).row d0 l (by omega : 0<r),
    (g.join (Nat.le_trans px b)).row d0 (Nat.le_trans l b) (by omega),d.eq l]

theorem Rebase.insert_join (e : Rebase X V a p g) (pr : Pre (V.take p) B) :
    B.join X a g=B.insert V p := by
  have d := (e.background.extend pr).join e.source
  have c := e.comp (insert_slot pr e.target).back
  apply d.unique c
  · rw [join_take,(B.insert_pre _ _).take_eq]
  intro i hi
  rw [retarget_old hi,Function.comp_apply,move_lt (Nat.lt_succ_of_le (e.old hi))]

variable [R : Rank h]

theorem Piece.gain (w : Piece P m t u i j d y z s) (x : Ballot P X m t u)
    (big : ¬ X ≺ₗ P.reduced m t d z s)
    (e : Rebase (X.repin P.n t u) V (P.n-1) p g) (b : Stored V p B) :
    ∃ Z, Veneer (P.chosen m t u d z s) B Z (P.n-1) g ∧ Z ≼ʳ V := by
  have eg := e.background.extend b.pre
  rw [x.actual] at eg
  have a : Emb ((P.actualTree m t u d z s).take (P.n-1)) B g := by rw [w.actualOld];exact eg
  have c := w.chosenPre
  have n := w.kin.qy
  have d0 : Emb ((P.chosen m t u d z s).take (P.n-1)) B g := by rw [c.small n];exact a
  have eq := (w.acceptBallot x big).join a b.mark
  rw [e.insert_join b.pre] at eq
  exact ⟨_,.join d0 n w.marked b.mark,(c.join n d0).desc.weak.trans (eq.trans b.rank)⟩

end BM.Table
