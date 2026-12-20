import BMMove
/-!
Inserting a detached prefix after a, retaining every later reference
to the original continuation.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

theorem take_pre_of_le (P : Table h) (old : a ≤ b) : Pre (P.take a) (P.take b) := by
  have hp := (P.take b).take_pre a
  rw [take_take,Nat.min_eq_right old] at hp
  exact hp

theorem same_pre (e : P.take a = Q.take a) (h : b ≤ a) : P.take b = Q.take b := by
  have t := congrArg (fun X => X.take b) e
  simpa only [take_take,Nat.min_eq_right h] using t

theorem Slot.off (slot : Slot P Q a h p a) (hi : a < i) (hi' : i ≤ Q.n) (hr : 0 < r) :
    P.p (i+(p-a)) r = move (a+1) (p-a) (Q.p i r) := by
  have := slot.left
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  rw [show a+v+(p-a)=p+v by omega]
  rcases slot.tail (by omega : 0 < v) hi' r hr with ⟨eq,h⟩|⟨u,hu,ep,eq⟩
  · have := h.le
    rw [←eq,move_lt (by omega : P.p (p+v) r < a+1)]
  rw [ep,eq,move_ge (by omega : a+1 ≤ a+u)]
  omega

theorem Slot.back (slot : Slot P Q a h p a) :
    Rebase Q P a p (move (a+1) (p-a)) := by
  have ha := slot.left
  have hq := slot.ge
  have hlen := slot.size
  have old : ∀ i, i ≤ a → move (a+1) (p-a) i = i :=
    fun _ h => move_lt (by omega) _
  have nr : ∀ i, a < i → move (a+1) (p-a) i = p+(i-a) := by
    intro i hi
    rw [move_ge (by omega : a+1 ≤ i)]
    omega
  refine ⟨⟨old 0 (by omega),?_,fun hij _ => move_mono hij,?_⟩,
    hq,by rw [old _ (by omega)];omega,hlen,fun hi _ => nr _ hi,?_⟩
  · have := move_high (a+1) (p-a) Q.n
    omega
  · intro i hi r hr
    by_cases e : i ≤ a
    · rw [old i e,old _ (Nat.le_trans (Q.le _ _) e),←common_initial slot.common e r]
      exact .one _ _ _
    rw [move_ge (by omega : a+1 ≤ i),←slot.off (by omega) hi hr]
    exact .one _ _ _
  intro i hi hv r hr
  rw [move_ge (by omega : a+1 ≤ i),slot.off hi hv hr]

theorem Rebase.insert (e : Rebase Q P a p f)
    (bg : P.take a = Q.take a) (old : ∀ i, i ≤ a → f i = i) : Slot P Q a h p a := by
  have eq := e.length
  refine ⟨e.le,Nat.le_refl _,e.target,e.source,by have := e.source;omega,?_,?_⟩
  · intro i r hi
    exact common_initial bg hi.le _
  intro u hu hv r hr
  rw [e.row hu hv hr]
  have hi := Nat.le_trans (Q.le _ r) hv
  by_cases b : Q.p (a+u) r ≤ a
  · rw [old _ b]
    apply Link.fixed
    by_cases hh : r ≤ h
    · exact .of_le b hh
    rw [Q.above (by omega : h < r)]
    exact .zero _ _ _
  rw [e.place (by omega) hi]
  exact .inr ⟨Q.p (a+u) r-a,by omega,rfl,by omega⟩

def insert (A Q : Table h) (a : Nat) := A.join Q a id

theorem insert_pre (A Q : Table h) (a : Nat) : Pre A (A.insert Q a) :=
  A.join_pre _ _ _

theorem insert_slot (d : Pre (Q.take a) A) (ha : a ≤ Q.n) :
    Slot (A.insert Q a) Q a h A.n a := by
  have e := (Emb.initial d).join ha
  apply e.insert
  · have h : a ≤ A.n := by have := d.le; rw [take_n] at this;omega
    exact ((A.insert_pre Q a).small h).symm.trans (by
      have t := d.take_eq
      rw [take_n,Nat.min_eq_left ha] at t
      exact t)
  intro i hi
  exact retarget_old hi _ _

theorem insert_marked (d : Pre (Q.take a) A) (ha : a ≤ Q.n)
    (ma : A.Marked) (mq : Q.Marked) : (A.insert Q a).Marked :=
  (insert_slot d ha).marked mq (by rw [(A.insert_pre Q a).take_eq];exact ma)

theorem insert_before (slot : Slot P Q a h p a) :
    P = (P.take p).insert Q a := by
  have hp : (P.take p).n = p := Nat.min_eq_left slot.le
  have d := take_pre_of_le P slot.left
  rw [slot.common] at d
  have hj := insert_slot d slot.ge
  rw [hp] at hj
  apply slot.back.unique hj.back
  · have f := ((P.take p).insert_pre Q a).take_eq
    rw [hp] at f
    exact f.symm
  exact fun _ _ => rfl

end BM.Table
