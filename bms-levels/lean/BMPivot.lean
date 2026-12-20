import BMStitch
/-! A witnessed first failure in the full input and its common continuation. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q A B C G X Y : Table h}

structure Pivot (P X C G : Table h) (d : Nat) : Prop extends Stage X C G d where
  original : P.Ordinary
  beginX : Pre X P

theorem Ordinary.pivot [R : Rank h] (o : P.Ordinary) (bad : ¬P.Standard) :
    Pivot P (P.take P.failure) P.atFault P.generator (P.atFault.copies P.generator) := by
  obtain ⟨_,_,f,c,g⟩ := locate_spec bad
  exact ⟨⟨Orbit.find c (f.plain (o.take _)) g,o.take _,f⟩,o,P.take_pre _⟩

theorem Slot.first (w : Slot P Q a s p q) (hp : p < P.n) :
    Q.p (q+1) 1 = P.p (p+1) 1 := by
  have z := w.tail (Nat.succ_pos 0) (by have := w.size;omega) 1 (Nat.succ_pos _)
  exact (z.same (Nat.le_of_lt_succ (P.lt (Nat.succ_pos _) _))).1.symm

theorem Slot.end_begin (w : Slot P Q a s p q) (o : P.Ordinary)
    (ha : q < Q.n → Chain Q 1 q a)
    (back : p < P.n → Chain P 1 p a)
    (e : 0 < s) (hq : q < Q.n) :
    Chain Q 1 q (Q.p (q+1) 1) := by
  have := w.size
  have hp : p < P.n := by omega
  have g := o _ hp 0
  rw [base,Nat.succ_sub_one] at g
  have c := g.squeeze (back hp) (w.detached.start hp)
  rw [w.first hp]
  exact (ha hq).trans (c.same fun i _ he =>
    w.flip.fixed (by unfold Safe;omega))

theorem Slot.parallel (w : Slot P Q a s p q) (z : Slot X Y a s p q)
    (pre : Pre X P) (heads : Y.take q = Q.take q) : Pre Y Q := by
  have hl := pre.le
  have := w.size
  have := z.size
  refine ⟨by omega,?_⟩
  intro i hi r
  by_cases he : i ≤ q
  · exact common_initial heads he _
  by_cases hr : r = 0
  · simp [hr]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ i by omega)
  rw [z.reloc (by omega : 0 < v) hi (by omega),w.reloc (by omega : 0 < v) (by omega)
    (by omega : 0 < r),pre.eq (by omega : p+v ≤ X.n)]

namespace Pivot

theorem hv (w : Pivot P X C G d) : G.root+d*G.w ≤ X.n := by rw [w.n];exact w.left

theorem hv' (w : Pivot P X C G d) : G.root+d*G.w ≤ P.n :=
  Nat.le_trans w.hv w.beginX.le

theorem anchor (w : Pivot P X C G d) : G.root < X.n :=
  Nat.lt_of_lt_of_le w.lt w.hv

theorem anchor' (w : Pivot P X C G d) : G.root < P.n :=
  Nat.lt_of_lt_of_le w.anchor w.beginX.le

theorem first (w : Pivot P X C G d) (hs : G.top = 1) :
    P.p (G.root+d*G.w) 1 = P.p G.root 1 := by
  rw [←w.beginX.eq w.hv,←w.beginX.eq (Nat.le_of_lt w.anchor)]
  exact w.sibling_root hs

theorem behind_sibling (w : Pivot P X C G d) (hs : G.top = 1) :
    Detached P (G.root-1) h (G.root-1+d*G.w) := by
  have ha := w.live.pos
  have := w.hv'
  apply w.original.detached (by omega) (by omega)
  intro _
  rw [show G.root-1+d*G.w+1=G.root+d*G.w by omega,w.first hs]
  have := P.lt ha 1
  omega

end Pivot
end BM.Table
