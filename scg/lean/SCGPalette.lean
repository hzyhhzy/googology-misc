import SCGTranspose

/-! A family of equally sized, mutually incomparable cubic control parts.
P is the number of downward ports. Increasing M gives larger rectangular tails. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
namespace Drum

variable {A : Type}

structure Palette (A : Type) where
  size : ℕ
  idx : A → Fin size
  inj : Function.Injective idx
  ports : ℕ
  M : ℕ
  rows : 3 ≤ M

namespace Palette
variable (D : Palette A)

def mid (a : A) := D.ports + 8 + (D.idx a).val * D.M
def cols (a : A) := D.M + 2 * (D.size - (D.idx a).val)
def n := 2 * (D.ports + 8) + 1 + (D.M + 2*D.size)*D.M

theorem layout (a : A) : Layout D.n (2 * D.mid a + 1) D.M (D.cols a) := by
  have g := D.rows
  refine ⟨by unfold mid; omega,g,by unfold cols; omega,?_⟩
  unfold n mid cols
  have k := Nat.mul_sub_right_distrib D.size (D.idx a).val D.M
  have l := Nat.mul_le_mul_right D.M (D.idx a).isLt.le
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

theorem big : D.ports + 8 < D.n := by
  unfold n
  omega

abbrev Space (D : Palette A) (_ : A) := Pt D.n

def control (a : A) : Graph (D.Space a) := graph (D.layout a).perm

def top (a : A) : D.Space a := (⟨0,by have := D.big; omega⟩,false)

def pin (a : A) (k : ℕ) : D.Space a :=
  (⟨min k D.ports + 1,by have := D.big; omega⟩,false)

theorem pin_distinct (a : A) (k l : ℕ) (hk : k < D.ports) (hl : l < D.ports)
    (e : D.pin a k = D.pin a l) : k = l := by
  have eq := congrArg (fun x => x.1.val) e
  simpa [pin,min_eq_left hk.le,min_eq_left hl.le] using eq

theorem core (a : A) : Bulk {x | x ≠ D.top a ∧ ∀ k, k < D.ports → x ≠ D.pin a k} := by
  have m := D.big
  apply Bulk.of_three (a := (⟨0,by omega⟩,true))
    (b := (⟨1,by omega⟩,true)) (c := (⟨2,by omega⟩,true))
  all_goals simp [top,pin,Fin.ext_iff]

def kit : Kit D.Space where
  part := D.control
  up := D.top
  pin := D.pin
  openAt _ k := k < D.ports
  full _ := full _ (by have := D.big; omega)
  cyclic _ := cyclic _ (by have := D.big; omega)
  free := D.core
  separate _ _ _ := by simp [top,pin,Fin.ext_iff]
  distinguish := D.pin_distinct

theorem reflects {a b : A} (h : (D.control a).Top (D.control b)) : a = b := by
  have e := stripe_length (D.layout a).stripe (D.layout b).stripe h
  unfold mid at e
  apply D.inj
  apply Fin.ext
  have m := Nat.add_left_cancel e
  exact le_antisymm (Nat.le_of_mul_le_mul_right m.le (by have := D.rows; omega))
    (Nat.le_of_mul_le_mul_right m.ge (by have := D.rows; omega))

def socket (a : A) (k : Option ℕ) : D.Space a :=
  match k with
  | none => D.top a
  | some x => D.pin a x

theorem first_half (a : A) (k : Option ℕ) :
    (D.socket a k).1.val + (D.socket a k).1.val < 2*D.mid a+1 := by
  cases k <;> simp only [socket,top,pin,mid] <;> omega

theorem label {a b : A} {g : D.Space a → D.Space b}
    (h : Routing (D.control a) (D.control b) g)
    {k : ℕ} (hk : k < D.ports) {l : Option ℕ}
    (hl : ∀ i, l = some i → i < D.ports) (e : g (D.pin a k) = D.socket b l) :
    l = some k := by
  obtain rfl : a = b := D.reflects ⟨g,⟨h⟩⟩
  have v := pin_eq (D.layout _).stripe (D.layout _).stripe h
    (D.first_half _ (some k)) (D.first_half _ l) e
  cases l with
  | none => simp [pin,socket,top,Fin.ext_iff] at v
  | some j =>
    have d := hl j rfl
    simp [pin,socket,Fin.ext_iff,min_eq_left hk.le,min_eq_left d.le] at v
    rw [v]

end Palette
#print axioms Palette.kit
#print axioms Palette.reflects
#print axioms Palette.label
end Drum
end
end SCG.Graph
