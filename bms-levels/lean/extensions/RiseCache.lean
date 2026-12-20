import RiseValues
/-! Numeric queries agree with ordinary depths for every valid plan. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


variable {H : Cache} {C : Plan}

theorem Out.evaluate (w : Out P a s p S T) (ha : 0 < a) (ok : Active P a T H)
    (hi : 0 < i) (hi' : i < S.width s p) (hr : 0 < r) :
    S.value s p a T H i r = P.depth (a+i) r := by
  induction S generalizing a s p T H i with
  | tip d b =>
    rw [Spine.tip_width] at hi'
    rw [Spine.value]
    by_cases f : i=1
    · rw [if_pos f,f];exact ok.head ha w.first hr
    rw [if_neg f,show i=2 by omega]
    exact (ok.next ha w.first b).tail hr (w.last hr)
  | more d b S ih =>
    rw [Spine.value]
    by_cases e : branch s p b
    · obtain ⟨l,hd,v'⟩ := (Out.fork e).mp w
      rw [Spine.two e] at hi'
      simp only [if_pos e]
      rcases Nat.lt_trichotomy i (S.width (s+b) b) with f|f|f
      · rw [if_pos f]
        exact ih l ha (ok.pure _) hi f
      · subst i
        rw [if_neg (Nat.lt_irrefl _),if_pos rfl]
        exact ok.head ha hd hr
      rw [if_neg (Nat.not_lt.mpr (Nat.le_of_lt f)),if_neg (Nat.ne_of_gt f)]
      have u := ih v' (by omega) (ok.next ha hd b)
        (by omega : 0 < i-S.width (s+b) b) (by omega)
      rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt f)] at u
      exact u
    rw [Spine.one e] at hi'
    rw [if_neg e]
    exact ih ((Out.stay e).mp w) ha (ok.stay _) hi hi'

theorem root_zero (P : Table h) (r : Nat) : P.depth 1 r = 0 :=
  depth_zero (by have := P.lt Nat.one_pos r;omega : P.p 1 r = 0)

theorem Plan.Valid.values [R : Rank h] (w : C.Valid h)
    (hi : 0 < i) (hi' : i ≤ C.width) (hr : 0 < r) :
    (C.output h).depth i r = C.value i r := by
  unfold value
  by_cases f : i = 1
  · rw [if_pos f,f,root_zero]
  rw [if_neg f]
  unfold width at hi'
  have ok : Active (C.output h) 1 (.run 1 C.initial) (fun _ _ => 0) :=
    Active.run (fun _ _ => (root_zero _ _).symm) _
  have q := w.result.2.evaluate Nat.one_pos ok (by omega : 0 < i-1) (by omega) hr
  rw [Nat.add_sub_of_le hi] at q
  exact q.symm

end BM.Table.Rise
