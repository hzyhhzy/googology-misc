import HardyCounting
import HardyElementary
import SCGRelayKit

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section


open Graph.Cylinder
variable {n k m s : ℕ}

def area (s : ℕ) := Scale.size s * Scale.size s * 4 + Scale.cap s
def extent (m : ℕ) := 64 + 2*(m + 9 + (2*m+1)*(3*m+8))
def pieces (m : ℕ) := 5^(2*m+1)*area (extent m)
def catalogue (m : ℕ) := (extent m+1)*2*(extent m+1)^extent m * area (extent m)
def room (m : ℕ) := pieces m + catalogue m + (3*m+8)

theorem area_card (S : Stamp s) : Fintype.card S.Space ≤ area s := by
  rw [Fintype.card_sum,Stamp.base_card]
  exact Nat.add_le_add_left (Stamp.count S) _

theorem area_rise (a : n ≤ k) : area n ≤ area k := by
  have e := Nat.mul_le_mul_right 4 (Nat.mul_le_mul a a)
  have d : Scale.m n ≤ Scale.m k := by unfold Scale.m;omega
  have g := Nat.mul_le_mul d d
  change Scale.grid n ≤ Scale.grid k at g
  have z : Scale.zones n ≤ Scale.zones k := by
    unfold Scale.zones Scale.extra Scale.cap
    omega
  have w : Scale.stride n ≤ Scale.stride k := by
    change 2*(2*(n*n*4+3*Scale.grid n+(Scale.grid n+6))+1) ≤
      2*(2*(k*k*4+3*Scale.grid k+(Scale.grid k+6))+1)
    omega
  have r := Nat.mul_le_mul_left 2 (Nat.mul_le_mul w (Nat.succ_le_succ z))
  exact Nat.add_le_add (Nat.mul_le_mul_right 4 (Nat.mul_le_mul r r)) (Nat.mul_le_mul_left 3 g)

theorem digits_upper (p : s ≤ extent m) : Stamp.digits s ≤ catalogue m := by
  have h := sigma_le (X := fun S : Stamp s => S.Space)
    (fun S => (area_card S).trans (area_rise p))
  have t : Fintype.card (Stamp s) = (s+1)*2*(s+1)^s := by
    simp [Stamp,Fintype.card_pi]
  rw [t] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right 2
    (Nat.succ_le_succ p)) ((Nat.pow_le_pow_left (Nat.succ_le_succ p) s).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) p))))

open Elementary in
theorem area_elem : Elementary area := by
  have ml := ((const 3).mul var).add (const 6)
  have gr := ml.mul ml
  have cap := (const 3).mul gr
  have ex := gr.add (const 6)
  have d := (((var.mul var).mul (const 4)).add cap).add ex
  have w := (const 2).mul (((const 2).mul d).add (const 1))
  have s := (const 2).mul (w.mul ((ex.add cap).add (const 1)))
  exact ((s.mul s).mul (const 4)).add cap

open Elementary in
theorem room_elem : Elementary room := by
  have x := ((const 2).mul var).add (const 1)
  have y := ((const 3).mul var).add (const 8)
  have e := (const 64).add ((const 2).mul ((var.add (const 9)).add (x.mul y)))
  have f := e.add (const 1)
  have p := ((const 5).pow x).mul (area_elem.comp e)
  have c := (((f.mul (const 2)).mul (f.pow e))).mul (area_elem.comp e)
  exact (p.add c).add y

#print axioms digits_upper
#print axioms room_elem

end
end SCG.Hardy
