import BMCommon
/-!
The last controller in a pumped gate is locally ordered with respect
to strict interior points. This suffices to exclude spurious low
controls when the critical column lies on a seam.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u : Nat} {P Q A B C G : Table h}

theorem Slide.reflect (w : Slide P Q u d m)
    (hi : u ≤ i) (hx : x ≤ P.n) (c : Chain Q r (x+d) (i+d)) : Chain P r x i := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have := c.le
    by_cases eq : x = i
    · rw [eq];exact .refl _
    have e := c.next (by omega)
    rw [w.copy (by omega) hx] at e
    have := e.le
    have := move_high u d (P.p x r)
    rw [move_ge (by omega : u ≤ P.p x r)] at e
    exact .step (ih _ (P.lt (by omega) _) (Nat.le_trans (P.le _ _) hx) e)

def Ceiling (P : Table h) : Prop :=
  ∀ ⦃r i⦄, P.root < i → Pair P r i P.n → Lead P r i P.n

theorem Live.ceiling (l : G.Live) (st : G.Standard) (k : Nat) : (G.pump k).Ceiling := by
  intro r x hi d
  have w := l.slide_pump st.marked k
  have hx := d.lt
  rw [l.pump_n] at hx
  rw [l.pump_root] at hi
  let i := x-k*G.w
  have e : x = i+k*G.w := by unfold i;omega
  have h1 : G.root < i := by omega
  have h2 : i < G.n := by omega
  have h3 := l.pos
  apply (st.good.mirror (u := G.root) (d := k*G.w) d (by omega : 0 < i) h2
    (Nat.le_refl _) _ _ _ _).lead
  · apply w.reflect (Nat.le_of_lt h1) (Nat.le_refl _)
    rw [←e,← l.pump_n];exact d.path
  · intro j _
    rw [e,w.copy h1 (Nat.le_of_lt h2)]
  · intro j _
    rw [l.pump_n,w.copy l.lt (Nat.le_refl _)]
  intro _ t ht hlen;omega

theorem Chain.unique_edge (c : Chain P r x y) (d : Chain P r x z)
    (hy : 0 < y) (hz : 0 < z) (e : P.p y r = P.p z r) : y = z := by
  rcases Nat.lt_trichotomy y z with h|h|h
  · have f := ((c.squeeze d (Nat.le_of_lt h)).next (Nat.ne_of_gt h)).le
    rw [← e] at f
    exact False.elim (Nat.not_le_of_lt (P.lt hy r) f)
  · exact h
  have f := ((d.squeeze c (Nat.le_of_lt h)).next (Nat.ne_of_gt h)).le
  rw [e] at f
  exact False.elim (Nat.not_le_of_lt (P.lt hz r) f)

theorem Common.root_chain (d : Common P Q) (op : P.Ordinary)
    (l : P.Live) (e : Q.p Q.n (P.top-1) = P.p P.n (P.top-1)) :
    Chain Q P.top (Q.p Q.n (P.top-1)) P.root := by
  have c := op _ (Nat.le_refl _) (P.top-1)
  rw [Nat.sub_add_cancel l,←l.root_eq] at c
  rw [e]
  exact d.path (P.lt l.npos _) c

theorem Ceiling.forced (cc : Q.Ceiling) (d : Common P Q)
    (op : P.Ordinary) (oq : Q.Ordinary) (l : P.Live) (g : Q.Live)
    (ht : P.top ≤ Q.top)
    (low : ∀ r, r ≤ Q.top → P.lower.p P.lower.n r = Q.seam r) : P = Q := by
  have hp : 0 < P.top := l
  have hlen := d.len
  have hl := l.lt
  have p := l.pos
  have q := g.pos
  have same : ∀ r, r < P.top → Q.p Q.n r = P.p P.n r := by
    intro r hr
    have e := low r (by omega)
    rw [l.lower_low hr,seam,if_pos (by omega : r < Q.top)] at e
    exact e.symm
  have link := d.root_chain op l (same _ (by omega))
  have eq : ∀ r, P.top ≤ r → r ≤ Q.top → Q.p P.root r = Q.seam r := by
    intro r hr hr'
    rw [←low _ hr',l.lower_high hr,d.past hl]
  rcases Nat.eq_or_lt_of_le ht with h|h
  · have h1 := oq _ (Nat.le_refl _) (P.top-1)
    rw [Nat.sub_add_cancel l,h,←g.root_eq] at h1
    have hr : P.root = Q.root := by
      have z := eq _ (Nat.le_refl _) ht
      rw [seam,if_neg (by omega : ¬P.top < Q.top)] at z
      rw [←h] at h1
      exact link.unique_edge h1 p q z
    apply d.eq
    intro r _
    rcases Nat.lt_trichotomy r P.top with e|e|e
    · exact (same r e).symm
    · rw [e,←l.root_eq,h,←g.root_eq,hr]
    rw [top_zero e,top_zero (by omega : Q.top < r)]
  have rootEq := eq _ (Nat.le_refl _) ht
  rw [seam,if_pos h] at rootEq
  have earlier : Q.root < P.root := by
    have e := g.root_le oq.marked ht
    have h1 := Q.lt p P.top
    omega
  have pair : Pair Q (P.top-1) P.root Q.n := by
    refine ⟨by have := Q.top_le;omega,p,by omega,Nat.le_refl _,?_,?_⟩
    · exact (Chain.one _ _ _).trans (by
        rw [same _ (by omega)]
        exact d.path (P.lt l.npos _) (l.root_chain op.marked (by omega)))
    rw [Nat.sub_add_cancel l];exact rootEq
  have split := cc earlier pair Q.top (by omega) (by
    intro j hj hj'
    rw [eq j (by omega) (by omega),seam,if_pos hj'])
  rw [←g.root_eq,eq _ ht (Nat.le_refl _),seam,if_neg (Nat.lt_irrefl _)] at split
  exact False.elim (Nat.not_le_of_lt (Q.lt q _) split)

end BM.Table
