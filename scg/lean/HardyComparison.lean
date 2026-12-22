import HardyTrace
import HardyLocal
import HardyQuartic

namespace SCG.Hardy
open scoped Classical
noncomputable section


/-- Natural-coefficient polynomials, with no assumption about the growth
or monotonicity of the functions being compared. -/
inductive Poly : (ℕ → ℕ) → Prop
  | var : Poly (fun n => n)
  | const (c : ℕ) : Poly (fun _ => c)
  | add {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)

variable {f g p q : ℕ → ℕ}

theorem Poly.comp (a : Poly p) (b : Poly q) : Poly (fun n => p (q n)) := by
  induction a with
  | var => exact b
  | const c => exact Poly.const c
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

theorem Poly.elem (a : Poly p) : Elementary p := by
  induction a with
  | var => exact Elementary.var
  | const c => exact Elementary.const c
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

def PolyLe (f g : ℕ → ℕ) := ∃ p, Poly p ∧ ∀ n, f n ≤ g (p n)
def PolyEq (f g : ℕ → ℕ) := PolyLe f g ∧ PolyLe g f

theorem PolyLe.trans {r} (a : PolyLe f g) (b : PolyLe g r) : PolyLe f r := by
  obtain ⟨p,h,u⟩ := a
  obtain ⟨q,k,v⟩ := b
  exact ⟨_,k.comp h,fun n => (u n).trans (v _)⟩

namespace Poly
theorem gauge_poly : Poly gauge :=
  let r := ((const 6).mul var).add (const 252)
  ((const 11).mul r).add (const 17)

theorem parameter_poly (h : ℕ) : Poly (parameter h) := by
  have t := (const 32).mul ((const 23).add ((gauge_poly.add (const 64)).mul gauge_poly))
  have a : parameter h = fun n =>
      32*(23+(gauge n+64)*gauge n)+4*h+64*n+63 := by
    funext n
    unfold parameter
    omega
  rw [a]
  exact ((t.add (const (4*h))).add ((const 64).mul var)).add (const 63)

theorem from_run (a : Poly p) (h : ℕ) : Poly (fun n => 12*p n+n+3*h+48) :=
  ((((const 12).mul a).add var).add (const (3*h))).add (const 48)

theorem to_run (a : Poly p) : Poly (fun n => 4*p n+12) :=
  ((const 4).mul a).add (const 12)
end Poly

def RunPoly := ∃ p, Poly p ∧ Controlled p
def LocalPoly := ∃ p, Poly p ∧ LocalControl p
def BoundedPoly := ∃ p, Poly p ∧ ∀ n t, Multi (n+1) t → t.length ≤ hardy (p n)

theorem RunPoly.toLocal (u : RunPoly) : LocalPoly := by
  obtain ⟨p,a,v⟩ := u
  exact ⟨p,a,v.localControl⟩

theorem LocalPoly.bound (u : LocalPoly) : BoundedPoly := by
  obtain ⟨p,a,v⟩ := u
  obtain ⟨h,d⟩ := local_certificate v
  exact ⟨_,a.from_run h,fun n t w => (Nat.le_add_left ..).trans (d n t w)⟩

theorem BoundedPoly.runs (u : BoundedPoly) : RunPoly := by
  obtain ⟨p,a,v⟩ := u
  exact ⟨_,a.to_run,needed a.elem v⟩

theorem local_iff : LocalPoly ↔ BoundedPoly :=
  ⟨LocalPoly.bound,fun h => h.runs.toLocal⟩

theorem run_iff : RunPoly ↔ BoundedPoly :=
  ⟨fun h => h.toLocal.bound,BoundedPoly.runs⟩

section
variable [IsWellFounded _ (Next subcubic)]

theorem simple_equiv : PolyEq sscg scg :=
  ⟨⟨_,Poly.var,simple_le⟩,⟨_,((Poly.const 4).mul Poly.var).add (Poly.const 5),
    fun n => (show scg n ≤ 4*scg n by omega).trans (multi_le n)⟩⟩

theorem hardy_le_simple : PolyLe hardy sscg := by
  obtain ⟨h,v⟩ := lower
  exact ⟨_,Poly.parameter_poly h,fun n => (v n).1⟩

theorem hardy_le_multi : PolyLe hardy scg := hardy_le_simple.trans simple_equiv.1

theorem growth_iff : PolyEq scg hardy ↔ LocalPoly := by
  rw [local_iff]
  constructor
  · rintro ⟨⟨p,a,v⟩,_⟩
    exact ⟨p,a,fun n t u => (scg_max n t u).trans (v n)⟩
  rintro ⟨p,a,v⟩
  refine ⟨⟨p,a,fun n => ?_⟩,hardy_le_multi⟩
  obtain ⟨t,h,r⟩ := scg_has n
  exact r.symm.le.trans (v n t h)

theorem growth_simple_iff : PolyEq sscg hardy ↔ LocalPoly := by
  rw [← growth_iff]
  exact ⟨fun h => ⟨simple_equiv.2.trans h.1,hardy_le_multi⟩,
    fun h => ⟨simple_equiv.1.trans h.1,hardy_le_simple⟩⟩

#print axioms run_iff
#print axioms local_iff
#print axioms hardy_le_multi
#print axioms growth_iff
#print axioms growth_simple_iff
end

end
end SCG.Hardy
