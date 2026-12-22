import HardyReserve
import HardyTransfer

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F Upper
variable {f P : ℕ → ℕ} {k i j b m n p : ℕ} {x : F} {l : List Trees}

/-- At each step f limits both the current number of columns and
the next size parameter. No monotonicity is assumed of f. -/
def Route (f : ℕ → ℕ) : ℕ → F → List Trees → Prop
  | _,_,[] => True
  | b,x,y::l => y.val < x ∧ y.val.count ≤ f b ∧ ∃ c ≤ f b, Route f c y.val l

theorem Route.raise (r : Route f b x l) {y : F} (e : x ≤ y) :
    Route f b y l := by
  cases l with
  | nil => trivial
  | cons _ _ => exact ⟨r.1.trans_le e,r.2⟩

theorem follow_route (u : ∀ t, f t ≤ pulse k (t+1)) (r : Route f b x l)
    (e : Rooted x) (floor : k+6 ≤ m) (d : b ≤ m) (t : j ≤ m) :
    j+l.length ≤ value (wide (k+4) x ++ waitUnit (k+4)) m := by
  induction l generalizing x j b m with
  | nil =>
    rw [List.length_nil,Nat.add_zero,value_eq (wide_room _ e)]
    exact t.trans (input_le ..)
  | cons y l ih =>
    obtain ⟨v,w,c,h,g⟩ := r
    have p := pulse.cover u floor d t
    have a : (wide (k+4) y.val ++ waitUnit (k+4)).count ≤ pulse (k+4) m :=
      (wide_size _ _).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left (k+6) w) (k+5)).trans
        ((Nat.le_add_right ..).trans p))
    obtain ⟨z,s,q⟩ := value_stop (wide_root _ e) (wide_room _ y.property) (wide_space _ v).le a
    rw [pay_unit _ _ (wide_room _ e),q,List.length_cons,
      show j+(l.length+1) = (j+1)+l.length by omega]
    have l' := pulse.above (k+4) m
    have b' := Nat.le_mul_of_pos_left (f b) (by omega : 0 < k+6)
    exact ih g y.property (by omega) (by omega) (by omega)

def routeMark (p k : ℕ) : Trees :=
  ⟨wide (k+4) (first p) ++ waitUnit (k+4),wide_room (k+4) (first_rooted _)⟩

def routeInput (p k n : ℕ) := (k+6)*(3*p+12)+(k+5)+n+1

theorem route_room (p k n : ℕ) : (routeMark p k).val.count ≤ routeInput p k n := by
  have v := wide_size (k+4) (first p)
  rw [first_count] at v
  exact v.trans ((Nat.le_add_right _ n).trans (Nat.le_succ _))

theorem route_hardy (u : ∀ t, f t ≤ pulse k (t+1)) (r : Route f n (first p) l) :
    n+l.length ≤ hardy (routeInput p k n) := by
  obtain ⟨m,s,w⟩ := enter_hardy (routeMark p k) (route_room p k n)
  rw [w,← value_eq (routeMark p k).property]
  unfold routeInput at s
  exact follow_route u r (first_rooted _) (by omega) (by omega) (by omega)

theorem route_poly (k : ℕ) (h : Poly P) : Poly (fun n => routeInput (P n) k n) :=
  ((((Poly.const (k+6)).mul (((Poly.const 3).mul h).add (Poly.const 12))).add
    (Poly.const (k+5))).add Poly.var).add (Poly.const 1)

#print axioms route_hardy
#print axioms route_poly

end
end SCG.Hardy
