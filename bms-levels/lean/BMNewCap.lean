import BMFindSource
/-! Direct references after the updated endpoint obey their stored row limits. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


namespace Update

theorem front_lt (w : Update P Q X Z C G d a s p q e f g) (hs : 1 < G.top)
    (hi : 0 < i) (ha : i < G.root) (hu : g i < (Z.quotient G d).n) :
    f i < G.root := by
  have z := w.beforeRoot hi ha
  have h : f i < X.n := by
    by_cases e : X.n ≤ f i
    · rw [(w.holds hi (by have := w.span.1;omega) e).2.2] at hu;omega
    omega
  exact Nat.lt_of_not_ge fun h' => z.region.stop h w.beginX.le ha h' (w.path hs)

theorem cap_inside (w : Update P Q X Z C G d a s p q e f g) (hs : 1 < G.top)
    (hi : 0 < i) (ha : i < G.root) (hy : G.root ≤ y) (hy' : y ≤ (Z.quotient G d).n)
    (hu : g i < y) (hr : e i < r) : Q.p y r ≠ i := by
  intro eq
  have z := w.beforeRoot hi ha
  have lt := w.front_lt hs hi ha (Nat.lt_of_lt_of_le hu hy')
  have src : ∃ j, G.root ≤ j ∧ j ≤ P.n ∧ P.p j r = i := by
    rcases Nat.eq_or_lt_of_le hy with h|h
    · subst y
      by_cases old : G.root < (Z.quotient G d).n ∨ r ≤ G.top
      · exact ⟨_,Nat.le_refl _,Nat.le_of_lt w.anchor',(w.old_anchor old).trans eq⟩
      have u := w.source_front hs (by omega) (by omega : G.top ≤ r)
      exact ⟨_,u.lower,w.beginX.le,(u.copy (Nat.le_refl _)).trans eq⟩
    obtain ⟨j,u⟩ := w.source_body hs h hy' (by omega : 0 < r) (by omega) (by omega)
    exact ⟨j,u.lower,Nat.le_trans u.upper w.beginX.le,(u.copy (Nat.le_refl _)).trans eq⟩
  obtain ⟨j,lo,up,e⟩ := src
  exact z.cap (Nat.lt_of_lt_of_le lt lo) up hr e

theorem keep_cap (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a) :
    Capped Q i (e i) (g i) := by
  intro y r hy hv hr
  rcases Nat.lt_or_ge q y with tail|up
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt tail)
    exact w.outer_cap hi ha (by omega) hv hy hr
  have hu := w.span.2.2.2
  have hei := w.span.2.1
  have lt : i < G.root := by
    rcases Nat.eq_or_lt_of_le (Nat.le_trans ha hei) with eq|lt
    · subst i
      have hs : 1 < G.top := by
        rcases w.kind with ⟨_,ea,_⟩|⟨z,_⟩
        · omega
        exact z
      rw [w.atHead hs] at hy;omega
    exact lt
  rcases Nat.lt_or_ge y G.root with low|high
  · rw [←w.frame low]
    apply (w.entry hi ha).cap _ (by have := w.anchor';omega : y ≤ P.n) hr
    exact Nat.lt_of_not_ge (fun e => Nat.not_le_of_lt hy (w.earlierEnd lt low e))
  have hs : 1 < G.top := by
    rcases w.kind with ⟨_,ea,_,_,eq,_⟩|⟨z,_⟩
    · have := w.live.pos;omega
    exact z
  exact w.cap_inside hs hi lt high (by omega) hy hr

end Update
end BM.Table
