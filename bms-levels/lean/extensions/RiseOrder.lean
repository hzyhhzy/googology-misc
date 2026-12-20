import RisePairs
/-! Standardness of the entire generated block from local comparisons. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


theorem Out.ordered (w : Out P a s p S T)
    (seed : Seed P a m S T) (ax : Axis P a m) (o : P.Ordinary) (syn : Tail.Sync a s p T)
    (br : P.p (a+S.width s p) 1 ≤ a)
    (hy : a < y) (he : y < a+S.width s p) (pair : Pair P r x y) : InOrder P r x y := by
  induction S generalizing a s p T with
  | tip d b =>
    rw [Spine.tip_width] at br he
    by_cases e : y=a+1
    · subst y
      exact w.first.order seed.pos seed.legal.1 seed.lower
        (by intros;omega) (w.leafRival seed br) pair
    rw [show y=a+2 by omega] at pair ⊢
    exact w.leafOrder seed ax o br pair
  | more d b S ih =>
    by_cases e : branch s p b
    · obtain ⟨l,hd,v'⟩ := (Out.fork e).mp w
      have heights := seed.tall
      have hd0 : 0 < d := seed.legal.1
      have ht := S.wide (s+b) b
      have small := w.smaller seed syn e br
      rw [Spine.two e] at he br
      rcases Nat.lt_trichotomy y (a+S.width (s+b) b) with f|f|f
      · exact ih l (seed.left syn) ax (syn.left e) (Nat.le_of_eq (hd.low Nat.one_pos hd0))
          hy f
      · subst y
        apply hd.order seed.pos hd0 seed.lower _ small pair
        intro i j hi hi' eq hj hj'
        exact (l.child seed.legal.2.2 hi hi').2 eq hj (Nat.le_trans hj' heights)
      have rv := syn.right e (by omega : a < a+S.width (s+b) b) (seed.track.le _)
      have hbr : P.p (a+S.width (s+b) b+S.width (s+b) b) 1 ≤ a+S.width (s+b) b := by
        rw [show a+S.width (s+b) b+S.width (s+b) b = a+S.width (s+b) b*2 by omega];omega
      exact ih v' (seed.shift hd) (ax.add hd hd0 seed.height) rv hbr f (by omega)
    rw [Spine.one e] at he br
    exact ih ((Out.stay e).mp w) seed.stay ax (syn.stay e) br hy he

theorem Out.good (w : Out P 1 s s S (.run 1 s)) (sz : P.n = S.width s s)
    (l : S.Legal h) (u : S.mass+s ≤ S.depth) (o : P.Ordinary) : P.Good := by
  have h1 : 1 ≤ P.n := by rw [sz];have := S.wide s s;omega
  have zero : ∀ r, P.p 1 r = 0 := fun r => by have := P.lt Nat.one_pos r;omega
  have seed : Seed P 1 S.depth S (.run 1 s) := by
    refine ⟨Nat.one_pos,h1,l,u,Nat.le_refl _,?_,.run _ Nat.one_pos _ _⟩
    rw [P.control_unique (.inl (rfl : (0:Nat)=0)) (fun r _ => zero r)]
    exact l.depth_pos
  have ax : Axis P 1 S.depth := by
    intro i r hi c _ _
    rw [show i=1 by have := c.le;omega,zero,zero]
  refine ⟨o,?_⟩
  intro r x y _ pair
  have := pair.pos
  have := pair.lt
  have := pair.le
  exact w.ordered seed ax o (.init _ _) (by rw [P.outside (by omega) Nat.one_pos];omega)
    (by omega) (by omega) pair

end BM.Table.Rise
