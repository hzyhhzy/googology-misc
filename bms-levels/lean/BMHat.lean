import BMRepair
/-! A temporary anchor after arbitrarily many additional copies. Low
edges return to a, high edges read the corresponding original anchors. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


def hat (A R : Table h) (s : Nat) :=
  R.drop.write (fun r => if r ≤ s then A.n else A.p A.n r)

structure Delay (A P T : Table h) (a s d m : Nat) : Prop where
  same : SameLow A P s
  endA : A.n = a
  late : Slide P T a d m
  extra : 0 < d
  high : s < m
  bound : s ≤ h

namespace Delay

theorem endP (w : Delay A P U a s d m) : P.n = a := w.same.len.symm.trans w.endA

theorem endU (w : Delay A P U a s d m) : U.n = a+d := by rw [w.late.len,w.endP]

theorem n (w : Delay A P U a s d m) : (A.hat U s).n = a+d := by
  rw [hat,write_n,drop_n,w.endU];have := w.extra;omega

theorem common (w : Delay A P U a s d m) : Common (A.hat U s) U := by
  refine ⟨w.n.trans w.endU.symm,?_⟩
  intro i hi r
  rw [w.n,←w.endU] at hi
  unfold hat
  rw [←(U.drop.write_pre _).eq (by rw [drop_n];omega : i ≤ U.drop.n),drop_p hi]

theorem tip (w : Delay A P U a s d m) (hr : 0 < r) :
    (A.hat U s).p (a+d) r = if r ≤ s then a else A.p a r := by
  by_cases hh : h < r
  · rw [above _ hh,if_neg (by have := w.bound;omega : ¬r ≤ s),above _ hh]
  have d1 := w.extra
  have bg : U.drop.n+1=a+d := by rw [drop_n,w.endU];omega
  have z : (fun j => if j ≤ s then A.n else A.p A.n j) r ≤ U.drop.n := by
    simp only [w.endA];have := A.le a r;split <;> omega
  have e := write_last (P := U.drop) (f := fun j => if j ≤ s then A.n else A.p A.n j) hr (by omega : r ≤ h) z
  rw [bg] at e
  unfold hat
  rw [e,w.endA]

theorem low (w : Delay A P U a s d m) (hr : 0 < r) (hs : r ≤ s) :
    (A.hat U s).p (a+d) r = a := by rw [w.tip hr,if_pos hs]

theorem slide (w : Delay A P U a s d m) : Slide A (A.hat U s) a d (s+1) := by
  have ext := w.extra
  have hn := w.endA
  have hi := w.high
  refine ⟨w.late.pos,by omega,by rw [w.n,hn],?_,?_,?_,?_⟩
  · intro i r h
    rw [w.common.past (by rw [w.n];omega : i < (A.hat U s).n),
      w.late.old (by omega : i < a ∨ i=a ∧ r < m)]
    rcases h with lt|⟨eq,h⟩
    · exact (w.same.past (by omega) _).symm
    have e := w.same.low (by omega : r ≤ s)
    rw [hn,w.endP] at e;rw [eq,e]
  · intro r hr
    rw [w.tip (by omega : 0 < r),if_neg (by omega : ¬r ≤ s)]
  · intro r hr
    by_cases eq : r=0
    · rw [eq];exact .base _ (by omega)
    exact .step (by rw [w.low (by omega : 0 < r) (by omega : r ≤ s)];exact .refl _)
  intro i h h'
  omega

theorem mask (w : Delay A P U a s d m) : Mask A (A.hat U s) s (move a d) := by
  refine ⟨w.slide.emb,by rw [w.endA,w.n,move_self],?_⟩
  intro r hr
  rw [w.n,w.endA,w.slide.high hr,move_lt (A.lt w.late.pos _)]

theorem marked (w : Delay A P U a s d m) (ma : A.Marked) (mu : U.Marked) :
    (A.hat U s).Marked := by
  apply w.mask.marked ma (by rw [w.common.drop];exact mu.take _)
  intro r hr hr'
  rw [w.n,w.low hr (by omega),w.low (Nat.succ_pos _) hr']
  exact .refl _

theorem emb (w : Delay A P U a s d m) (e : Emb A P id) : Emb (A.hat U s) U id := by
  have hn := w.endA
  refine ⟨rfl,Nat.le_of_eq w.common.len,fun h _ => h,?_⟩
  intro i hi r hr
  rcases Nat.eq_or_lt_of_le hi with he|lt
  · subst i
    rw [w.n,w.tip hr]
    simp only [id_eq]
    by_cases lo : r ≤ s
    · rw [if_pos lo];exact w.late.low (Nat.lt_of_le_of_lt lo w.high)
    rw [if_neg lo]
    have c := e.hit (Nat.le_of_eq hn.symm) r
    have z := w.late.emb.path (Nat.le_of_eq w.endP.symm) c
    simp only [id_eq,move_self,move_lt (A.lt w.late.pos _)] at z
    exact z
  rw [w.common.past lt];exact .one _ _ _

theorem low_same (w : Delay A P U a s d m) (v : Delay B P U a s d m) :
    SameLow (A.hat U s) (B.hat U s) s := by
  refine ⟨w.common.trans v.common.flip,?_⟩
  intro r hr
  rw [w.n,v.n]
  by_cases hz : r=0
  · rw [hz,base,base]
  rw [w.low (by omega) hr,v.low (by omega) hr]

end Delay
end BM.Table
