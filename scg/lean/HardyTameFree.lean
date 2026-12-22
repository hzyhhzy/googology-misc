import HardyMarch
import HardyConnected

namespace SCG.Hardy
open scoped Classical
noncomputable section


open Upper
open Buchholz (O)
variable {l : List SimpleCode} {r n j p d b : ℕ} {a θ : O}
  {s : single.Pt} {v : List (Free p)} {P : ℕ → ℕ}

def fastPrice (p r : ℕ) (x : Free p) := pulse r (p+cost x.val+1)

def FasterFree (P : ℕ → ℕ) := ∃ r, ∀ p,
  Tiered (allOf single (Free p)) (excluded p) (fun _ => 0)
      (P p) (pulse r (p+1)) (fastPrice p r)

theorem FasterFree.exact (e : FasterFree P) : Exact := by
  obtain ⟨r,u⟩ := e
  exact exact_iff_noK.mpr fun p => Fixed.strict ⟨P p,(u p).plain⟩

def firstMargin (r n : ℕ) := 2*firstCost n+1+pulse r (firstCost n+1)
def advance (r n : ℕ) :=
  firstMargin r n+1+2^(firstMargin r n)+pulse r (firstMargin r n+1)

theorem firstMargin_le (r n : ℕ) : n ≤ firstMargin r n := by
  unfold firstMargin firstCost
  omega

theorem advance_tame (r : ℕ) : Tame (advance r) := by
  have x := first_poly.elem.tame
  have u : Tame (firstMargin r) :=
    (((Tame.const 2).mul x).add (Tame.const 1)).add ((Tame.phase r).comp x)
  exact ((u.add (Tame.const 1)).add u.exp).add ((Tame.phase r).comp u)

theorem run_faster (w : Sized (allOf single (Free p)) (excluded p)
      (budget (P p)) (fun _ => 0) (fastPrice p r) s v a d)
    (a' : a < θ) (bad : Plain j l) (minorFree : ∀ y ∈ l, NoK p y)
    (fr : ∀ y ∈ l, ∀ z ∈ v, ¬simple z.val y)
    (base : p+j ≤ firstMargin r b) (prior : d ≤ firstMargin r b) :
    ∃ o, March (advance r) b θ o ∧ o.length = l.length+1 := by
  induction l generalizing j θ b v a d with
  | nil =>
    have h : 2^d ≤ advance r b := by
      have e := Nat.pow_le_pow_right Nat.zero_lt_two prior
      unfold advance
      omega
    exact ⟨[a],⟨a',Named.more w.size h,_,le_rfl,trivial⟩,rfl⟩
  | cons x l ih =>
    let y : Free p := ⟨x,minorFree _ (List.mem_cons_self ..)⟩
    have u : Fresh (excluded p) v y := fun z g q =>
      fr x (List.mem_cons_self ..) z g ((excluded_iff _ _).mp q)
    obtain ⟨c,m,t⟩ := w.step (single.refl _) (show (allOf single _).on s y from trivial) u
    obtain ⟨z,bad'⟩ := List.pairwise_cons.mp bad.bad
    have sk : cost x ≤ j := bad.fits.1
    have cst : fastPrice p r y ≤ pulse r (firstMargin r b+1) :=
      pulse.mono r (show p+cost x+1 ≤ firstMargin r b+1 by omega)
    have nz : 0 < 2^(firstMargin r b) := Nat.two_pow_pos _
    have q : max d 0 + fastPrice p r y ≤ firstMargin r (advance r b) := by
      apply le_trans _ (firstMargin_le ..)
      unfold advance
      omega
    have fresh : ∀ a ∈ l, ∀ z ∈ y::v, ¬simple z.val a := by
      intro o u i i'
      rcases List.mem_cons.mp i' with rfl|r'
      · exact z o u
      exact fr o (List.mem_cons_of_mem x u) i r'
    obtain ⟨o,l',g⟩ := ih (j := j+1) (b := advance r b) t m ⟨bad',bad.fits.2⟩
      (fun _ w => minorFree _ (List.mem_cons_of_mem x w)) fresh (by
        apply le_trans _ (firstMargin_le ..)
        unfold advance
        omega) q
    have h : 2^d ≤ advance r b := by
      have e := Nat.pow_le_pow_right Nat.zero_lt_two prior
      unfold advance
      omega
    exact ⟨a::o,⟨a',Named.more w.size h,_,le_rfl,l'⟩,by simp [g]⟩

theorem FasterFree.flex (e : FasterFree P) (h : Monotone P) :
    Flexible (fun n => P (firstCost n)) := by
  obtain ⟨r,z⟩ := e
  refine ⟨_,advance_tame r,fun n t w => ?_⟩
  obtain ⟨l,g,_,q⟩ := simple_convert w
  cases l with
  | nil => exact ⟨[],trivial,by simp at q ⊢;omega⟩
  | cons x l =>
    have c : cost x ≤ firstCost n := g.fits.1
    obtain ⟨u,w⟩ := List.pairwise_cons.mp g.bad
    obtain ⟨a,v,k⟩ := z (cost x) PUnit.unit
    have e : budget (P (cost x)) < budget (P (firstCost n)+1) := add_lt_add_right
      (Buchholz.level_lt (Nat.lt_succ_of_le (h c))) _
    have t' := (k.name ↑(0:ℕ) _ e (by simp [single])).lower v
    rw [Nat.zero_add] at k
    have d : Plain (firstCost n+1) l := ⟨w,g.fits.2⟩
    have j : pulse r (cost x+1) ≤ pulse r (firstCost n+1) := pulse.mono r (Nat.succ_le_succ c)
    obtain ⟨o,z,u⟩ := run_faster k t' d (fun y h => avoids_clique (u y h)) (by simp)
      (b := n) (by unfold firstMargin;omega) (by unfold firstMargin;omega)
    exact ⟨o,z,by simp at q;omega⟩

theorem FasterFree.growth (e : FasterFree P) (h : Poly P) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      PolyEq scg hardy ∧ PolyEq sscg hardy := by
  letI w := e.exact.choose
  have z := growth_flex_iff.mpr ⟨_,h.comp first_poly,e.flex h.mono⟩
  exact ⟨e.exact,w,z,growth_simple_iff.mpr (growth_iff.mp z)⟩

#print axioms FasterFree.flex
#print axioms FasterFree.growth

end
end SCG.Hardy
