import RiseLex
/-! First-row children of one anchor have decreasing heights.
The stream beneath a right anchor cannot beat its left copy. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


namespace Out

theorem child (w : Out P a s p S T) (l : S.Legal h)
    (hi : a < i) (hi' : i < a+S.width s p) :
    a ≤ P.p i 1 ∧ (P.p i 1 = a → ∀ ⦃r⦄, 0 < r → r ≤ S.depth → P.p i r = a) := by
  induction S generalizing a s p T with
  | tip d b =>
    rw [Spine.tip_width] at hi'
    by_cases e : i = a+1
    · subst i
      exact ⟨Nat.le_of_eq (w.first.low Nat.one_pos l.1).symm,fun _ _ hr hu => w.first.low hr hu⟩
    rw [show i=a+2 by omega,w.last Nat.one_pos,T.front Nat.one_pos l.2.2]
    exact ⟨by omega,by omega⟩
  | more d b S ih =>
    have ht : d < S.depth := l.2.1
    by_cases e : branch s p b
    · obtain ⟨u,hd,v'⟩ := (fork e).mp w
      rw [Spine.two e] at hi'
      rcases Nat.lt_trichotomy i (a+S.width (s+b) b) with f|f|f
      · obtain ⟨x,y⟩ := ih u l.2.2 hi f
        exact ⟨x,fun eq _ hr hu => y eq hr (Nat.le_trans hu (Nat.le_of_lt ht))⟩
      · subst i
        exact ⟨Nat.le_of_eq (hd.low Nat.one_pos l.1).symm,fun _ _ hr hu => hd.low hr hu⟩
      have h := (ih v' l.2.2 f (by omega)).1
      have := S.wide (s+b) b
      exact ⟨by omega,by omega⟩
    rw [Spine.one e] at hi'
    obtain ⟨x,y⟩ := ih ((stay e).mp w) l.2.2 hi hi'
    exact ⟨x,fun eq _ hr hu => y eq hr (Nat.le_trans hu (Nat.le_of_lt ht))⟩

theorem smaller (w : Out P a s p (.more d b S) T)
    (seed : Seed P a m (.more d b S) T) (syn : Tail.Sync a s p T)
    (e : branch s p b) (br : P.p (a+(Spine.more d b S).width s p) 1 ≤ a) :
    Rival P a (a+S.width (s+b) b) := by
  obtain ⟨l,_,v'⟩ := (fork e).mp w
  have ht := S.wide (s+b) b
  rw [Spine.two e] at br
  intro t ht' _ st _ r hr prev
  have len : t < S.width (s+b) b := by
    by_cases u : S.width (s+b) b ≤ t
    · have c := st _ (by omega) u
      rw [show a+S.width (s+b) b+S.width (s+b) b=a+S.width (s+b) b*2 by omega] at c
      omega
    omega
  rw [Nat.add_sub_cancel_left,v'.cells ht' len hr,l.cells ht' len hr]
  have lt : 0 < S.width (s+b) b := by omega
  have f := Dom.fork lt seed.track.le syn b
  apply f.col seed.pos (Nat.le_refl _) S (s+b) b t _ hr
  intro j hj hj'
  rw [← v'.cells ht' len hj,←l.cells ht' len hj]
  simpa only [Nat.add_sub_cancel_left] using prev j hj hj'

theorem leafRival (w : Out P a s p (.tip d b) T)
    (seed : Seed P a m (.tip d b) T) (br : P.p (a+3) 1 ≤ a) :
    Rival P a (a+1) := by
  intro t ht _ st _ r hr _
  have f : t = 1 := by
    by_cases z : 2 ≤ t
    · have u := st 2 (by omega) z
      change a+1 ≤ P.p (a+3) 1 at u;omega
    omega
  subst t
  rw [Nat.add_sub_cancel_left,w.first hr]
  by_cases e : r ≤ d
  · rw [if_pos e,move_self]
    exact Nat.le_of_lt_succ (P.lt (Nat.succ_pos _) _)
  have hd : m ≤ d := seed.height
  have t : b + T.len ≤ m := seed.small
  rw [w.last hr,(T.push (a+1) b).zero (.inr (by rw [Tail.len_push];omega))]
  omega

end Out
end BM.Table.Rise
