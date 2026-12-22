import HardyMinimal
import HardyNormal
import SCGExclude
import SCGAtZero

namespace SCG.Hardy
open scoped Classical
noncomputable section


open Upper
open Buchholz (O κo ψ)
variable {l : List SimpleCode} {h r n j p d b : ℕ} {a θ : O}
  {s : single.Pt} {v : List (Free p)} {P : ℕ → ℕ}

def priceFree (p r : ℕ) (x : Free p) : ℕ := tower r (p+cost x.val)

def FreeControl (P : ℕ → ℕ) (r : ℕ) :=
  ∀ p, Priced (allOf single (Free p)) (excluded p) (budget (P p)) (fun _ => 0)
    (tower r p) (priceFree p r)

theorem FreeControl.exact (e : FreeControl P r) : Exact :=
  exact_iff_noK.mpr fun p => Fixed.strict ⟨P p,(e p).plain⟩

theorem run_free (bound : ∀ m, 2^(m+tower r m)+m+1 ≤ tower h m)
    (w : Sized (allOf single (Free p)) (excluded p) (budget (P p)) (fun _ => 0)
      (priceFree p r) s v a d)
    (a' : a < θ) (bad : Plain j l) (minorFree : ∀ y ∈ l, NoK p y)
    (fr : ∀ y ∈ l, ∀ z ∈ v, ¬simple z.val y) (base : p+j ≤ b) (prior : 2^d ≤ b) :
    ∃ o, Descent h b θ o ∧ o.length = l.length+1 := by
  induction l generalizing j θ b v a d with
  | nil => exact ⟨[a],⟨a',Named.more w.size prior,trivial⟩,rfl⟩
  | cons x l ih =>
    let y : Free p := ⟨x,minorFree _ (List.mem_cons_self ..)⟩
    have u : Fresh (excluded p) v y := fun z g q =>
      fr x (List.mem_cons_self ..) z g ((excluded_iff _ _).mp q)
    obtain ⟨c,m,t⟩ := w.step (single.refl _) (show (allOf single _).on s y from trivial) u
    obtain ⟨z,bad'⟩ := List.pairwise_cons.mp bad.bad
    have sk : cost x ≤ j := bad.fits.1
    have cst : priceFree p r y ≤ tower r b := tower.rise r (show p+cost x ≤ b by omega)
    have d' : d ≤ b := Nat.lt_two_pow_self.le.trans prior
    have e := bound b
    have q : 2^(max d 0 + priceFree p r y) ≤ tower h b :=
      (Nat.pow_le_pow_right Nat.zero_lt_two (show max d 0 + priceFree p r y ≤ b+tower r b
        by omega)).trans (by omega)
    have fresh : ∀ a ∈ l, ∀ z ∈ y::v, ¬simple z.val a := by
      intro o u i i'
      rcases List.mem_cons.mp i' with rfl|r'
      · exact z o u
      exact fr o (List.mem_cons_of_mem x u) i r'
    obtain ⟨o,l',g⟩ := ih (j := j+1) (b := tower h b) t m ⟨bad',bad.fits.2⟩
      (fun _ w => minorFree _ (List.mem_cons_of_mem x w)) fresh (by
        rw [← Nat.add_assoc]
        exact (Nat.succ_le_succ base).trans ((Nat.succ_le_succ (Nat.le_add_left ..)).trans e)) q
    exact ⟨a::o,⟨a',Named.more w.size prior,l'⟩,by simp [g]⟩

theorem priced_start (v : Priced (allOf single (Free p)) (excluded p)
    (budget (P p)) (fun _ => 0) (tower r p) (priceFree p r))
    (q : P p ≤ n) (s : single.Pt) :
    ∃ a < cutoff n, Sized (allOf single (Free p)) (excluded p) (budget (P p))
      (fun _ => 0) (priceFree p r) s [] a (tower r p) := by
  obtain ⟨a,h,w⟩ := v s
  have e : budget (P p) < budget (n+1) := add_lt_add_right
    (Buchholz.level_lt (Nat.lt_succ_of_le q)) _
  have t := w.name ↑(0:ℕ) _ e (by simp [single])
  rw [Nat.zero_add] at w
  exact ⟨a,t.lower h,w⟩

#print axioms FreeControl.exact
#print axioms run_free
#print axioms priced_start

end
end SCG.Hardy
