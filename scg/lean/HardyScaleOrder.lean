import HardyTameFree

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F Upper
open Buchholz (O)
variable {f g u V P : ℕ → ℕ} {k m p n d b c : ℕ} {α : O} {l : List O}

/-- The target may be evaluated at *any* larger input. The comparison
does not require any general monotonicity theorem for Hardy functions. -/
def ScaleLe (f g : ℕ → ℕ) := ∃ V, Tame V ∧ ∀ n m, V n ≤ m → f n ≤ g m
def ScaleEq (f g : ℕ → ℕ) := ScaleLe f g ∧ ScaleLe g f

theorem ScaleLe.trans (h : ScaleLe f g) (q : ScaleLe g u) : ScaleLe f u := by
  obtain ⟨V,a,b⟩ := h
  obtain ⟨W,c,d⟩ := q
  exact ⟨_,c.comp a,fun n m t => (b n _ le_rfl).trans (d _ _ t)⟩

theorem scale_iff : ScaleLe f g ↔ ∃ k, ∀ n m, pulse k (n+1) ≤ m → f n ≤ g m := by
  constructor
  · rintro ⟨V,⟨k,h⟩,u⟩
    exact ⟨k,fun n m t => u n m ((h _).trans t)⟩
  rintro ⟨k,u⟩
  exact ⟨_,Tame.phase k,u⟩

theorem PolyLe.scale (h : PolyLe f g) (u : Monotone g) : ScaleLe f g := by
  obtain ⟨V,a,b⟩ := h
  exact ⟨V,a.elem.tame,fun n _ t => (b n).trans (u t)⟩

theorem route_any {l : List Trees} (u : ∀ t, f t ≤ pulse k (t+1))
    (r : Route f n (first p) l) (a : routeInput p k n ≤ m) :
    n+l.length ≤ hardy m := by
  obtain ⟨i,s,w⟩ := enter_hardy (routeMark p k) ((route_room p k n).trans a)
  rw [w,← value_eq (routeMark p k).property]
  unfold routeInput at a
  exact follow_route u r (first_rooted _) (by omega) (by omega) (by omega)

theorem route_tame (k : ℕ) (h : Tame P) : Tame (fun n => routeInput (P n) k n) :=
  ((((Tame.const (k+6)).mul (((Tame.const 3).mul h).add (Tame.const 12))).add
    (Tame.const (k+5))).add Tame.var).add (Tame.const 1)

theorem Flexible.any (h : Flexible P) (t : Tame P) :
    ∃ V, Tame V ∧ ∀ n m, V n ≤ m → ∀ t, Multi (n+1) t → n+t.length ≤ hardy m := by
  obtain ⟨f,z,a⟩ := h
  obtain ⟨k,u⟩ := z.markup
  refine ⟨_,route_tame k (t.add (Tame.const 8)),fun n m i t d => ?_⟩
  obtain ⟨l,v,w⟩ := a n t d
  obtain ⟨y,o,j⟩ := v.enter
  exact (Nat.add_le_add_left (w.trans_eq j.symm) n).trans (route_any u o i)

theorem March.shift (h : March f b α l) (w : ∀ n, n ≤ V n) (d : Monotone f) (e : b ≤ V c) :
    March (fun n => f (V n)) c α l := by
  induction l generalizing b c α with
  | nil => trivial
  | cons _ _ ih =>
    obtain ⟨u,v,i,q,t⟩ := h
    exact ⟨u,v.more (d e),i,q.trans (d e),ih t (w i)⟩

def FlexScale := ∃ P, Tame P ∧ Flexible P

theorem flex_of_ceiling (w : Tame P) (h : ∀ n t, Multi (n+1) t → t.length ≤ hardy (P n)) :
    FlexScale := by
  obtain ⟨g,r⟩ := chalk_elem 0
  obtain ⟨d,u⟩ := read_elem
  have v := ((Tame.const 4).mul w).add (Tame.const 12)
  let S (n : ℕ) := 4*(P n)+12
  let V (n : ℕ) := max n (S n)
  have o : Tame V := Tame.var.max v
  refine ⟨_,((Tame.const 3).mul v).add (Tame.const 15),_,
    (Tame.scale (g+1+d)).comp o,fun n t a => ?_⟩
  obtain ⟨y,i,b⟩ := trace_hardy (h := 0) (n := S n) (p := P n) le_rfl
  have k := global_local r i (tower.step ..).le
  have z := standard_fall u (tower.compose d (g+1) (S n)).le _ (read_first _).le k
  exact ⟨y.map readValue,z.march.shift (V := V) (fun _ => le_max_left ..)
    (fun _ _ => tower.rise _) (le_max_right ..),by rw [List.length_map];exact (h n t a).trans b⟩

#print axioms scale_iff
#print axioms Flexible.any
#print axioms flex_of_ceiling

end
end SCG.Hardy
