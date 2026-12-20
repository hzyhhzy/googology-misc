import BMExternal
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h}

theorem Live.lower_nonfit (l : Y.Live) (z : OutAt Y.lower C a t)
    (nf : ¬Fits Y C a) (mc : C.Marked) :
    Y.top ≤ t ∧ a ≤ Y.root ∧ ∀ r, 0 < r → Y.lower.p Y.lower.n r < a → Y.top ≤ r := by
  have ht : Y.top ≤ t := by
    by_cases e : t < Y.top
    · have nz := z.src
      have lt := z.left
      rw [l.lower_low e] at nz lt
      exact False.elim (nf (.inr ⟨t,z.row,nz,lt,z.ref,z.right,
        fun j hj => (l.lower_low (Nat.lt_trans hj e)).symm.trans (z.low j hj)⟩))
    omega
  have hc : 0 < C.p C.n Y.top :=
    Nat.lt_of_lt_of_le z.ref (mc.row_le (Nat.le_refl _) ht)
  refine ⟨ht,?_,?_⟩
  · by_cases cut : Y.root < a
    · have hm : C.p C.n Y.top < a := by
        rcases Nat.eq_or_lt_of_le ht with eq|lt
        · rw [eq];exact z.right
        rw [←z.low _ lt,l.lower_high (Nat.le_refl _)]
        exact Nat.lt_trans (Y.lt l.pos _) cut
      have d : Fits Y C a := .inr ⟨Y.top,l,by rw [←l.root_eq];exact l.pos,
        by rw [←l.root_eq];exact cut,hc,hm,fun j hj =>
          (l.lower_low hj).symm.trans (z.low j (Nat.lt_of_lt_of_le hj ht))⟩
      exact False.elim (nf d)
    omega
  intro r hr h1
  by_cases cut : r < Y.top
  · have e := z.low r (Nat.lt_of_lt_of_le cut ht)
    have c := Nat.lt_of_lt_of_le hc (mc.row_le (Nat.le_refl _) (Nat.le_of_lt cut))
    have d : Fits Y C a := .inr ⟨r,hr,by rw [←l.lower_low cut,e];exact c,
      by rw [←l.lower_low cut];exact h1,c,by rw [←e];exact h1,fun j hj =>
        (l.lower_low (Nat.lt_trans hj cut)).symm.trans
          (z.low j (Nat.lt_trans hj (Nat.lt_of_lt_of_le cut ht)))⟩
    exact False.elim (nf d)
  omega

theorem Selected.source (w : Selected X Z C a) (mc : C.Marked)
    (hr : 0 < r) (hx : 0 < Z.p Z.n r) (he : Z.p Z.n r < a) (ne : Z ≠ X) :
    ∃ Y, Fall X Y ∧ Y.Live ∧ Y.lower = Z ∧ a ≤ Y.root ∧ Y.top ≤ r := by
  obtain ⟨Y,h,l,eq,nf⟩ := w.prev.resolve_left ne
  obtain ⟨t,z⟩ := w.witness hr hx he
  subst Z
  have g := l.lower_nonfit z nf mc
  exact ⟨Y,h,l,rfl,g.2.1,g.2.2 _ hr he⟩

theorem Deck.no_cap (w : Deck P a v s) (e : ¬P.Slips a v s)
    (hp : 0 < P.p P.n r) (he : P.p P.n r < a) : P.cutAt a v = 0 := by
  have hr : r ≤ P.top := by
    by_cases hi : P.top < r
    · rw [top_zero hi] at hp;omega
    omega
  have hs := w.live.root_le w.ordinary.marked hr
  have h1 := w.limit
  by_cases hc : 0 < P.cutAt a v
  · have hi := (cutAt_hit hc).1
    unfold Slips at e
    have ht : P.cutAt a v = P.top := by omega
    rw [ht,←w.live.root_eq] at hi;omega
  omega

theorem OutAt.projects (z : OutAt P C a r) (p : Deck P a v s) (c : Deck C a v s)
    (steady : ¬C.Slips a v s) :
    P.cutAt a v = 0 ∧ C.cutAt a v = 0 ∧ ¬P.Slips a v s ∧
    OutAt (P.project a v) (C.project a v) a r := by
  have hc := c.no_cap steady z.ref z.right
  have hp : P.cutAt a v = 0 := by
    apply (cutAt_spec p.pos).mpr
    intro j hj
    rcases Nat.lt_or_ge j r with lo|hi
    · rw [z.low _ lo];exact (cutAt_spec c.pos).mp hc j hj
    have e := p.ordinary.marked.row_le (Nat.le_refl _) hi
    exact fun d => Nat.not_le_of_lt z.left (Nat.le_trans d.1 e)
  have h1 : r ≤ P.top := by
    by_cases hi : P.top < r
    · have h := z.src;rw [top_zero hi] at h;omega
    omega
  have h2 := p.live.root_le p.ordinary.marked h1
  have h3 := z.left
  have h4 := p.lt
  refine ⟨hp,hc,by unfold Slips;omega,?_⟩
  have eq1 : (P.project a v).p (P.project a v).n r = P.p P.n r := by
    rw [P.project_clear p.pos p.av p.endV hp z.row,sink_lt z.left]
  have eq2 : (C.project a v).p (C.project a v).n r = C.p C.n r := by
    rw [C.project_clear c.pos c.av c.endV hc z.row,sink_lt z.right]
  refine ⟨z.row,by rw [eq1];exact z.src,by rw [eq1];exact z.left,
    by rw [eq2];exact z.ref,by rw [eq2];exact z.right,?_⟩
  intro j hj
  by_cases hj0 : j = 0
  · rw [hj0,p.pred,c.pred,z.low 0 z.row]
  rw [P.project_clear p.pos p.av p.endV hp (by omega),C.project_clear c.pos c.av c.endV hc
    (by omega),z.low _ hj]

theorem Stage.externalFit (w : Stage P C G d) (e : G.root+d*G.w < C.n)
    (fit : Fits P C G.root) :
    ¬P.Slips G.root (G.root+d*G.w) G.top ∧
    Fits (P.quotient G d) (C.quotient G d) G.root := by
  rcases fit with eq|⟨r,z⟩
  · subst P
    exact ⟨w.steady e,.inl rfl⟩
  obtain ⟨_,_,steady,p⟩ := z.projects (w.deck e) (w.base.deck e) (w.steady e)
  exact ⟨steady,by rw [w.body e,w.base.body e];exact .inr ⟨r,p⟩⟩

end BM.Table
