import BMCombine
/-!
Transport of genuine descent over an embedded background. Every
intermediate table retains the common prefix. A transported step is
bounded by one ordinary term of the larger table.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

theorem Desc.between (w : Desc Y Z) (e : Desc Z X) (px : Pre D X) (py : Pre D Y) :
    Pre D Z := by
  have d := e.trans px.desc
  by_cases h : Z = D
  · subst Z; exact Pre.refl _
  rcases d.lex h with ⟨_,p⟩|⟨i,r,q⟩
  · exact p
  exact False.elim (w.noLess (q.leftExt py).lex)

theorem Desc.stays (w : Desc Y Z) (e : Desc Z X)
    (tx : t ≤ X.n) (_ty : t ≤ Y.n) (bg : X.take t = Y.take t) :
    t ≤ Z.n ∧ X.take t = Z.take t := by
  have p := w.between e (X.take_pre t) (Pre.by_take bg)
  have eq : (X.take t).n = t := Nat.min_eq_left tx
  have le := p.le
  rw [eq] at le
  have g := p.take_eq
  rw [eq] at g
  exact ⟨le,g.symm⟩

theorem Step.keep (w : Step X Y) (_tx : t ≤ X.n) (ty : t ≤ Y.n)
    (bg : X.take t = Y.take t) : t < Y.n := by
  rcases Nat.eq_or_lt_of_le ty with e | l
  · have p := Pre.by_take bg.symm
    rw [take_all _ (by omega : Y.n ≤ t)] at p
    exact False.elim (p.noLess w.lex)
  exact l

theorem Rebase.step_fit (d : Rebase Y Q t a g) (nt : t < Y.n)
    (hm : Q.Marked) (k : Nat) :
    ∃ F, Emb (Y.expand k) (Q.expand k) F ∧ ∀ i, i ≤ Y.n → F i = g i := by
  by_cases hl : Y.Live
  · exact d.aligned_old hl (d.last nt) (d.top_eq nt).symm (d.root_eq nt hl) hm _
  have hq : ¬Q.Live := by unfold Live at hl ⊢; rw [d.top_eq nt];exact hl
  rw [inert hl,inert hq]
  exact ⟨g,d.toEmb.drop (by omega),fun _ _ => rfl⟩

theorem Rebase.place_term (b : Rebase X P t a f) (d : Rebase Y Q t a g)
    (bg : P.take a = Q.take a) (same : ∀ i, i ≤ t → f i = g i)
    (nt : t < Y.n) (hm : Q.Marked) (eq : X = Y.expand k) :
    ∃ F, Emb P (Q.expand k) F ∧ ∀ i, i ≤ a → F i = i := by
  subst X
  obtain ⟨G,e,old⟩ := d.step_fit nt hm k
  have hw := d.length
  have ha : a < Q.n := by omega
  have pre : Pre (P.take a) (Q.expand k) := by
    rw [bg]
    refine ⟨by rw [take_n];have := Q.drop_le k;omega,?_⟩
    intro i hi r
    rw [take_n] at hi
    rw [Q.take_p (by omega : i ≤ a),expand_old (by omega : i < Q.n)]
  refine ⟨_,b.restore pre e (fun i hi => (same _ hi).trans (old i (by omega)).symm) ?_,
    fun _ hi => combo_old hi⟩
  intro _
  rw [old _ nt,d.index (by omega : 0 < 1) nt]
  omega

variable [R : Rank h]

theorem Rebase.term (b : Rebase X P t a f) (d : Rebase Y Q t a g)
    (bg : P.take a = Q.take a) (same : ∀ i, i ≤ t → f i = g i)
    (nt : t < Y.n) (hm : Q.Marked) (eq : X = Y.expand k) :
    P ≼ʳ Q.expand k := by
  obtain ⟨_,e,_⟩ := b.place_term d bg same nt hm eq
  exact e.rank (hm.expand _)

theorem Rebase.step (b : Rebase X P t a f) (d : Rebase Y Q t a g)
    (old : X.take t = Y.take t) (bg : P.take a = Q.take a)
    (same : ∀ i, i ≤ t → f i = g i) (hm : Q.Marked) (st : Step X Y) :
    P ≺ʳ Q := by
  have nt := st.keep b.source d.source old
  obtain ⟨_,k,eq⟩ := st
  have := d.length
  exact (b.term d bg same nt hm eq).thenBelow (expand_below (by omega) _)

theorem Rebase.transport (b : Rebase X P t a f) (d : Rebase Y Q t a g)
    (old : X.take t = Y.take t) (bg : P.take a = Q.take a)
    (same : ∀ i, i ≤ t → f i = g i) (my : Y.Marked) (hm : Q.Marked)
    (desc : Desc Y X) : P ≼ʳ Q := by
  induction desc generalizing Q g with
  | refl =>
    rw [b.unique d bg same]
    exact .refl _
  | @cons Y Z X st sub ih =>
    obtain ⟨ht,hx⟩ := st.desc.stays sub b.source d.source old
    have hi := d.background
    rw [←old,hx] at hi
    have ea : (Q.take a).n = a := Nat.min_eq_left d.target
    have e := hi.join ht
    rw [ea] at e
    let U := (Q.take a).join Z t g
    have eb : U.take a = Q.take a := by
      have hh := (Q.take a).join_take Z t g
      rwa [ea] at hh
    have zmark := my.desc st.desc
    have umark : U.Marked := e.marked zmark (by rw [eb]; exact hm.take _)
    have first : U ≺ʳ Q := e.step d (hx.symm.trans old) eb
      (fun _ hi => retarget_old hi _ _) hm st
    have rest : P ≼ʳ U := ih b e hx (bg.trans eb.symm)
      (fun i hi => (same i hi).trans (retarget_old hi _ _).symm) zmark umark
    exact (rest.thenBelow first).weak

end BM.Table
