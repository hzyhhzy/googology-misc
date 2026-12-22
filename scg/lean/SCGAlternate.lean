import SCGSew

namespace SCG.Bit
open scoped Classical Fin.CommRing
variable {A B : Type} {x y : A → Bit} {a b c d : List A} {p q : A}
open Graph

theorem tot_add (x y : A → Bit) (a : List A) :
    tot (x+y) a = tot x a + tot y a := by
  induction a with
  | nil => simp
  | cons p a ih => rw [tot_cons,tot_cons,tot_cons,Pi.add_apply,ih,add_add_add_comm]

theorem inter_add_left (x y z : A → Bit) (a : List A) :
    inter (x+y) z a = inter x z a + inter y z a := by
  induction a with
  | nil => simp [inter]
  | cons p a ih =>
    rw [inter,inter,inter,Pi.add_apply,add_mul,ih,add_add_add_comm]

theorem inter_add_right (x y z : A → Bit) (a : List A) :
    inter x (y+z) a = inter x y a + inter x z a := by
  induction a with
  | nil => simp [inter]
  | cons p a ih =>
    rw [inter,inter,inter,tot_add,mul_add,ih,add_add_add_comm]

theorem tot_pulse (nd : a.Nodup) (hp : p ∈ a) : tot (pulse p) a = 1 := by
  unfold tot
  rw [← List.sum_toFinset _ nd]
  exact (Finset.sum_eq_single_of_mem p (List.mem_toFinset.mpr hp)
    (fun _ _ d => pulse_off d)).trans (pulse_self _)

def Ordered (f : A → ℕ) (a : List A) := a.Pairwise fun i j => f i ≤ f j

theorem inter_pulse {f : A → ℕ} (nd : a.Nodup) (ord : Ordered f a) (hp : p ∈ a)
    (hq : q ∈ a) (ne : f p ≠ f q) :
    inter (pulse p) (pulse q) a = if f p < f q then 1 else 0 := by
  induction a with
  | nil => simp at hp
  | cons v a ih =>
    obtain ⟨d,n⟩ := List.nodup_cons.mp nd
    obtain ⟨w,s⟩ := List.pairwise_cons.mp ord
    by_cases e : v = p
    · subst v
      have m := (List.mem_cons.mp hq).resolve_left (fun g => ne (congrArg f g.symm))
      have z : ∀ r ∈ a, pulse p r = 0 := fun r u => pulse_off (fun b => d (b ▸ u))
      rw [inter,pulse_self,tot_pulse n m,inter_zero_left z,if_pos ((w _ m).lt_of_ne ne)]
      simp
    rw [inter,pulse_off e,zero_mul,zero_add]
    have m := (List.mem_cons.mp hp).resolve_left (Ne.symm e)
    rcases List.mem_cons.mp hq with rfl|t
    · have z : ∀ r ∈ a, pulse q r = 0 := fun r u => pulse_off (fun b => d (b ▸ u))
      rw [inter_zero_right z,if_neg (w _ m).not_gt]
    exact ih n s m t

theorem alternating {r s : A} {f : A → ℕ} (nd : a.Nodup) (ord : Ordered f a)
    (hp : p ∈ a) (hq : q ∈ a) (hr : r ∈ a) (hs : s ∈ a)
    (l : f p < f q) (m : f q < f r) (n : f r < f s) :
    inter (pulse p + pulse r) (pulse q + pulse s) a = 1 := by
  have k := l.trans (m.trans n)
  rw [inter_add_left,inter_add_right,inter_add_right,inter_pulse nd ord hp hq l.ne,
    inter_pulse nd ord hp hs k.ne,inter_pulse nd ord hr hq m.ne',inter_pulse nd ord hr hs n.ne,
    if_pos l,if_pos k,if_neg m.not_gt,if_pos n]
  decide

#print axioms alternating

end SCG.Bit
