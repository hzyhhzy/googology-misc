import BMSlotScreen
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


def TailRecord (P : Table h) (p q : Nat) (f g : Nat → Nat) :=
  ∀ ⦃t⦄, 0 < t → p+t ≤ P.n → g (q+t) = q+(f (p+t)-p)

namespace Slot

theorem control (w : Slot P Q a s p q) (hu : 0 < u) (hv : q+u ≤ Q.n) :
    P.control (p+u) = Q.control (q+u) := by
  apply P.control_unique
  · by_cases hz : Q.control (q+u)=0
    · exact .inl hz
    exact .inr (Nat.ne_of_gt ((w.tail hu hv _ (Nat.pos_of_ne_zero hz)).pos.mpr
      (Nat.pos_of_ne_zero (Q.at_control hz))))
  intro r hr
  have h := (w.tail hu hv r (by omega)).pos
  rw [Q.above_control hr] at h;omega

theorem terminal (w : Slot P Q a s p q) (hu : 0 < u) (hv : q+u ≤ Q.n)
    (hi : Link a s p q 1 i j)
    (d : Terminal P i (p+u) r) : Terminal Q j (q+u) r := by
  refine ⟨(w.control hu hv).symm.trans d.control,?_⟩
  intro z hz ht c
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ z by omega)
  exact d.last (by omega : p+u < p+t) (by have := w.size;omega)
    (w.path ht (by omega) (.inner (by omega)) hi c)

theorem covered (w : Slot P Q a s p q) (record : TailRecord P p q f g)
    (hv : 0 < v) (hy : q+v ≤ Q.n) (hr : 0 < r)
    (zero : P.p (p+v) (r+1) = 0)
    (kt : p < k) (ji : j ≤ q+(k-p)) (hk : k ≤ P.p (p+v) r) (endK : p+v ≤ f k) :
    Covered Q g r j (q+v) := by
  have n := w.size
  have lim := P.le (p+v) r
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt kt)
  have t0 : 0 < t := by omega
  refine ⟨?_,q+t,by omega,((w.tail hv hy _ hr).offset w t0).mp hk,?_⟩
  · have h := (w.tail hv hy (r+1) (by omega)).pos
    rw [zero] at h;omega
  rw [record t0 (by omega)];omega


variable {e b' : Nat → Nat}

theorem secure (w : Slot P Q a s p q) (record : TailRecord P p q f g)
    (hu : 0 < u) (lt : u < v) (hv : q+v ≤ Q.n) (hr : 0 < r)
    (d : Protected P f r (p+u) (p+v)) : Protected Q g r (q+u) (q+v) := by
  have n := w.size
  refine ⟨w.leaf (by omega) d.1,?_⟩
  rcases d.2 with t|⟨eq,lead⟩|⟨zero,k,lo,hi,endK⟩
  · exact .inl (w.terminal (by omega) hv (.inner hu) t)
  · exact .inr (.inl ⟨by rw [record hu (by omega),eq];omega,w.lead hu lt hv lead⟩)
  exact .inr (.inr (w.covered record (by omega) hv hr zero (by omega) (by omega) hi endK))

theorem node (w : Slot P Q a s p q) (record : TailRecord P p q f g)
    (hu : 0 < u) (d : Node P e f (p+u)) (row : b' (q+u) = e (p+u)) :
    Node Q b' g (q+u) := by
  let v := f (p+u)-p
  have n := w.size
  have h1 := d.region.le
  have h2 := d.region.base
  have eq : f (p+u)=p+v := by unfold v;omega
  have eq' : g (q+u)=q+v := record hu d.le
  refine ⟨by omega,by rw [row];exact d.rows,?_,?_,?_,?_⟩
  · rw [eq'];exact w.region hu (by rw [←eq];exact d.region)
  · rw [eq',row];exact w.cap hu (by rw [←eq];exact d.cap)
  · rw [eq'];exact w.screen hu (by omega) (by rw [←eq];exact d.screen)
  intro r y hr hs pair
  rw [row] at hs
  have lt := pair.lt
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ y by omega)
  exact w.secure record hu (by omega) pair.le hr (d.safe hr hs (w.pair hu pair))

end Slot
end BM.Table
