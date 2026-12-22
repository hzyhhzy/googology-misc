import HardyResidual

namespace SCG.Hardy
open scoped Classical
noncomputable section


open Upper
variable {P : ℕ → ℕ} {r h n : ℕ}

theorem Poly.mono (u : Poly P) : Monotone P := by
  induction u with
  | var => exact fun _ _ l => l
  | const _ => exact fun _ _ _ => le_rfl
  | add _ _ ih it => exact fun _ _ l => Nat.add_le_add (ih l) (it l)
  | mul _ _ ih it => exact fun _ _ l => Nat.mul_le_mul (ih l) (it l)

def firstCost (n : ℕ) := 4*(n+1)+2

theorem first_poly : Poly firstCost :=
  ((Poly.const 4).mul (Poly.var.add (Poly.const 1))).add (Poly.const 2)

theorem reserve_height (r : ℕ) :
    ∃ h, (∀ m, 2^(m+tower r m)+m+1 ≤ tower h m) ∧
      ∀ n, 2^tower r (firstCost n)+2*firstCost n+1 ≤ tower h n := by
  have t : Elementary (tower r) := ⟨r,fun _ => le_rfl⟩
  have m := first_poly.elem
  have q := ((Elementary.var.add t).exp.add Elementary.var).add (Elementary.const 1)
  have p := ((t.comp m).exp.add ((Elementary.const 2).mul m)).add (Elementary.const 1)
  obtain ⟨h,d⟩ := q.add p
  exact ⟨h,fun n => (Nat.le_add_right ..).trans (d n),fun n => (Nat.le_add_left ..).trans (d n)⟩

theorem FreeControl.run (e : FreeControl P r) (m : Poly P)
    (bound : ∀ t, 2^(t+tower r t)+t+1 ≤ tower h t)
    (base : 2^tower r (firstCost n)+2*firstCost n+1 ≤ tower h n)
    (l : List SimpleCode) (t : Plain (firstCost n) l) :
    ∃ o, Descent h (tower h n) (cutoff (P (firstCost n))) o ∧ o.length = l.length := by
  cases l with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons x l =>
    have c : cost x ≤ firstCost n := t.fits.1
    obtain ⟨u,w⟩ := List.pairwise_cons.mp t.bad
    obtain ⟨a,v,k⟩ := priced_start (e (cost x)) (m.mono c) PUnit.unit
    have d : Plain (firstCost n+1) l := ⟨w,t.fits.2⟩
    have q := Nat.pow_le_pow_right Nat.zero_lt_two (tower.rise r c)
    have pos := Nat.two_pow_pos (tower r (firstCost n))
    exact run_free bound k v d (fun y h => avoids_clique (u y h)) (by simp)
      (by omega) (q.trans (by omega))

theorem FreeControl.standard (e : FreeControl P r) (m : Poly P) :
    StandardControl (fun n => P (firstCost n)) := by
  obtain ⟨h,a,b⟩ := reserve_height r
  refine ⟨h,fun n t v => ?_⟩
  obtain ⟨l,g,_,q⟩ := simple_convert v
  obtain ⟨o,w,u⟩ := e.run m a (b n) l g
  exact ⟨o,w,by omega⟩

theorem FreeControl.bounded (e : FreeControl P r) (m : Poly P) : BoundedPoly :=
  (standard_iff.mpr ⟨_,m.comp first_poly,e.standard m⟩).bound

theorem FreeControl.growth (e : FreeControl P r) (m : Poly P) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      PolyEq scg hardy ∧ PolyEq sscg hardy := by
  have t := local_iff.mpr (e.bounded m)
  letI w := e.exact.choose
  exact ⟨e.exact,w,growth_iff.mpr t,growth_simple_iff.mpr t⟩

#print axioms FreeControl.standard
#print axioms FreeControl.growth

end
end SCG.Hardy
