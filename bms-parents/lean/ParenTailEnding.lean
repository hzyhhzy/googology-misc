import ParenTailInside
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace TailMirror
variable (w : TailMirror P Q i j p q)
include w

theorem aligned (a : q≤x) (c : LastSpan Q j s x l) (m : Q.control l≤s)
    (hit : Q.p l (Q.control l)=j) (pos : 0<Q.control l) :
    ∃ u v, x=q+u ∧ l=q+v ∧ LastSpan P i s (p+u) (p+v) ∧ P.control (p+v)≤s ∧
      P.p (p+v) (P.control (p+v))=i ∧ 0<P.control (p+v) := by
  have := c.span.lt
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤l)
  refine ⟨u,v,rfl,rfl,w.flip.last c,?_⟩
  rw [w.ctrl (by omega) c.right.le]
  exact ⟨m,(w.hit (by omega) c.right.le pos).mpr hit,pos⟩

theorem ending (mp : P.Marked) (mq : Q.Marked) (w0 : Watch P i t)
    (a : q≤x) (old : t+q≤x+p) (hs : 1<s)
    (c : LastSpan Q j s x l) (m : Q.control l≤s)
    (hit : Q.p l (Q.control l)=j) (pos : 0<Q.control l) :
    Interior Q j x l := by
  obtain ⟨u,v,rfl,rfl,e,d,k,z⟩ := w.aligned a c m hit pos
  exact w.inner mp mq c.right.le (w0.ending hs (by omega) e d k z)

theorem late (z : LastSpan Q j s x l) (g : q<l) : q≤x := by
  by_cases e : x<q
  · exact False.elim (Nat.not_le_of_lt g (z.span.force w.right z.left.base e))
  omega

theorem priorCap (c : Capped Q j s (q+u)) : Capped P i s (p+u) := w.flip.cap c

end TailMirror

end BM.Table
