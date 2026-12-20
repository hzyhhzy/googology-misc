import BMAbsorb
/-!
A strict descent between sibling trees supplies either a proper
prefix witness or a term whose next seam is still in the tree.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

structure Twig (Y : Table h) (t : Nat) : Prop where
  pos : t < Y.n
  path : Chain Y 1 Y.n (t+1)

theorem Twig.of_chain (n : t < Y.n)
    (e : ∀ i, t+1 < i → i ≤ Y.n → t < Y.p i 1) : Twig Y t := by
  refine ⟨n,?_⟩
  have st : Y.Stream (t+1) (Y.n-(t+1)) := by
    intro v hv hv'
    exact e _ (by omega) (by omega)
  have c := st.chain
  rw [Nat.add_sub_of_le n] at c
  exact c

theorem Twig.rebase (d : Twig Y t) (e : Rebase Y Q t a g) : Twig Q a := by
  have ht := d.pos
  refine ⟨by have := e.length;omega,?_⟩
  have c := e.path (Nat.le_refl _) d.path
  rw [e.last ht,e.index (by omega : 0 < 1) ht] at c
  exact c

theorem Twig.earlier (d : Twig Y t) (o : Y.Ordinary) (hi : t+1 < i) (hi' : i ≤ Y.n) :
    t < Y.p i 1 := o.inside (Nat.le_refl _) d.path hi hi'

structure Sibling (X Y : Table h) (t : Nat) : Prop where
  old : X.take t = Y.take t
  mark : Y.Marked
  x : Twig X t
  y : Twig Y t
  first : X.p (t+1) 1 = Y.p (t+1) 1
  inside : ∀ i, t+1 < i → i ≤ X.n → t < X.p i 1
  desc : Desc Y X
  ne : Y ≠ X

/-- A usable term of the generating tree. -/
def Usable (Y : Table h) (t : Nat) :=
  1 < Y.top ∨ t+1 < Y.root

theorem Usable.rebase (u : Y.Usable t) (e : Rebase Y Q t a g) (nt : t < Y.n)
    (hl : Y.Live) : Q.Usable a := by
  unfold Usable
  rw [e.top_eq nt,←e.root_eq nt hl]
  rcases u with h|h
  · exact .inl h
  rw [e.place (by omega : t < Y.root) (Nat.le_of_lt hl.lt)]
  omega

theorem Sibling.short (w : Sibling X Y t) (d : Desc Y.drop X) : t < Y.drop.n := by
  have x := w.x.pos
  have y := w.y.pos
  rw [drop_n]
  by_cases he : t = Y.n-1
  · have q : Pre Y.drop X := by
      rw [drop,←he,←w.old]
      exact X.take_pre _
    exact False.elim (d.noLess (.inl ⟨by rw [drop_n];omega,q⟩))
  omega

variable [R : Rank h]

include R in
theorem Sibling.supply (w : Sibling X Y t) :
    (t < Y.drop.n ∧ Desc Y.drop X) ∨
    (Y.Live ∧ Y.Usable t ∧ ∃ l, 0 < l ∧ Desc (Y.expand l) X) := by
  by_cases early : Desc Y.drop X
  · exact .inl ⟨w.short early,early⟩
  have first : ∃ k, Desc (Y.expand k) X := by
    have d := w.desc
    cases d with
    | refl => exact False.elim (w.ne rfl)
    | cons s d =>
      obtain ⟨_,k,rfl⟩ := s
      exact ⟨k,d⟩
  obtain ⟨l,dl⟩ := first
  have hl : Y.Live := by
    by_cases e : Y.Live
    · exact e
    rw [inert e] at dl
    contradiction
  have pl : 0 < l := by
    by_cases e : l=0
    · rw [e,expand_zero] at dl; contradiction
    omega
  right
  refine ⟨hl,?_,l,pl,dl⟩
  have hpos : 0 < Y.top := hl
  by_cases high : 1 < Y.top
  · exact .inl high
  have m : Y.top = 1 := by omega
  have hx := w.x.pos
  have hy := w.y.pos
  have y1 : Y.p Y.n 1 = Y.root := by rw [hl.root_eq,m]
  have prev : Pre Y.drop X := by
    have le : Y.drop ≺ₗ X := by
      rcases lex_total Y.drop X with h|h|h
      · exact h
      · exact False.elim (early (by rw [h]; exact .refl _))
      have d : Desc Y X := w.desc
      have e := (drop_step hl.npos).desc
      exact False.elim (early ((e.compare d).resolve_right fun f => f.noLess h))
    rcases le with ⟨_,p⟩|⟨i,r,f⟩
    · exact p
    exact False.elim (w.desc.noLess (f.leftExt (Y.take_pre _)).lex)
  have lw : Y.n ≤ X.n := by
    have q : Y.drop ≠ X := fun e => early (by rw [e]; exact .refl _)
    have := prev.n_lt q
    rw [drop_n] at this
    omega
  have leading : X.p Y.n 1 ≤ Y.p Y.root 1 := by
    by_cases low : X.p Y.n 1 ≤ Y.p Y.root 1
    · exact low
    have d := hl.term_diff pl
    have better : Diff (Y.expand l) X Y.n 1 := by
      refine ⟨hl.npos,d.left,lw,?_,?_,?_⟩
      · intro i hi r
        rw [d.cols _ hi,←prev.eq (by rw [drop_n];omega : i ≤ Y.drop.n),drop_p hi]
      · intro i hi
        rw [show i=0 by omega,base,base]
      rw [hl.expand_seam pl,seam,if_neg high]
      omega
    exact False.elim (dl.noLess better.lex)
  right
  have uy := Y.lt hl.pos 1
  rcases Nat.eq_or_lt_of_le hy with h|h
  · have ef := w.first
    change t+1 = Y.n at h
    rw [h,y1] at ef
    omega
  have fx := w.inside Y.n h lw
  omega

end BM.Table
