import ParenSpan
/-!
Detached copies. Work first with an embedding into a larger table.
It can be composed as each additional crossed boundary is traversed.
Only the final operation needs to erase the intermediate padding.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


variable {p : Nat} {f : Nat → Nat}

/-- An embedded copy of P after a, with the first p columns of X
still available as an independent prefix. -/
structure SpanCopy (X P : Table h) (a p : Nat) (f : Nat → Nat) : Prop extends Emb P X f where
  mp : X.Marked
  pos : a ≤ p
  len : p < P.n
  eq : X.take p = P.take p
  fix : ∀ i, i ≤ a → f i = i
  gap : p < f (a+1)

theorem SpanCopy.hit_before (w : SpanCopy X P a p f) (hi : a < i) (hi' : i ≤ P.n) :
    p < f i := Nat.lt_of_lt_of_le w.gap (w.weak hi hi')

theorem SpanCopy.next (w : SpanCopy X P a p f) (hi : a < i) (hi' : i ≤ P.n)
    (hy : b < a) (edge : P.p i 1 = b+1) [R : Rank h] :
    ∃ Y g, SpanCopy Y P b p g ∧ Y ≈ʳ X := by
  have ht := w.hit_before hi hi'
  have ha := w.pos
  have hn := w.size hi'
  have c := w.hit hi' 1
  rw [edge, w.fix _ hy] at c
  let l := f i-1
  have hl : l+1 = f i := by unfold l;omega
  let V := (X.take l).insert X b
  have d : Repeat V X b l :=
    duplicate w.mp (by omega) (by omega) (by rw [hl];exact c)
  have e := d.back.toEmb
  refine ⟨V,_,⟨w.toEmb.comp e,d.markP,by omega,w.len,?_,?_,?_⟩,d.rank⟩
  · exact (same_pre d.equal (by omega : p ≤ l)).trans w.eq
  · intro j hj
    rw [Function.comp_apply,w.fix _ (by omega),move_lt (by omega : j < b+1)]
  rw [Function.comp_apply,w.fix _ hy,move_self];omega

variable [R : Rank h]

theorem Span.reserve (w : Span P a z) (mp : P.Marked) (ha : a ≤ p) (hp : p < z) :
    ∃ X f, SpanCopy X P a p f ∧ X ≈ʳ P := by
  have le := w.le
  have aux (b : Nat) (lo : a ≤ b) (X : Table h) (f : Nat → Nat)
      (e : SpanCopy X P b p f) (eq : X ≈ʳ P) :
      ∃ Y g, SpanCopy Y P a p g ∧ Y ≈ʳ P := by
    induction b using Nat.strongRecOn generalizing X f with
    | ind b ih =>
      rcases Nat.eq_or_lt_of_le lo with l|l
      · subst b;exact ⟨_,_,e,eq⟩
      have := e.pos
      obtain ⟨i,hi,hi',u,v⟩ := w.cross l (by omega)
      cases hv : P.p i 1 with
      | zero => omega
      | succ j =>
        obtain ⟨Y,g,d,ey⟩ := e.next hi (by omega) (by omega : j < b) hv
        exact ih j (by omega) (by omega) Y g d (ey.trans eq)
  exact aux p ha P id
    ⟨.id _,mp,Nat.le_refl _,by omega,rfl,fun _ _ => rfl,Nat.lt_succ_self _⟩ (.refl _)

omit R in
theorem SpanCopy.embed (w : SpanCopy X P a p f) (e : Slot Q P a h p a)
    (eq : Q.take p = P.take p) : ∃ g, Emb Q X g := by
  let g := fun i => if i ≤ p then i else f (i-(p-a))
  have pos := w.pos
  have len := w.len
  have size := e.size
  have np : p < Q.n := by omega
  have xp : p < X.n := Nat.lt_of_lt_of_le w.gap (w.size (by omega))
  have ini : ∀ i, i ≤ p → g i = i := fun _ hi => if_pos hi
  have late : ∀ i, a < i → g (i+(p-a)) = f i := by
    intro i hi; unfold g; rw [if_neg (by omega : ¬i+(p-a) ≤ p), Nat.add_sub_cancel]
  refine ⟨g,ini 0 (by omega),?_,?_,?_⟩
  · have eqn : Q.n = P.n+(p-a) := by omega
    rw [eqn,late _ (by omega)];exact w.bound
  · intro i j ij hj
    by_cases hi : i ≤ p
    · rw [ini _ hi]
      by_cases h : j ≤ p
      · rwa [ini _ h]
      rw [show j = (j-(p-a))+(p-a) by omega,late _ (by omega)]
      exact Nat.lt_of_le_of_lt hi (w.hit_before (by omega) (by omega))
    unfold g
    rw [if_neg hi,if_neg (by omega : ¬ j ≤ p)]
    exact w.mono (by omega) (by omega)
  intro i hi r hr
  by_cases small : i ≤ p
  · rw [ini _ small,ini _ (Nat.le_trans (Q.le _ _) small),
      common_initial (eq.trans w.eq.symm) small r]
    exact .one _ _ _
  let j := i-(p-a)
  have hj : a < j := by unfold j;omega
  have jh : j ≤ P.n := by unfold j;omega
  rw [show i = j+(p-a) by unfold j;omega,late j hj,e.off hj jh hr]
  have tgt : g (move (a+1) (p-a) (P.p j r)) = f (P.p j r) := by
    by_cases lo : P.p j r ≤ a
    · rw [move_lt (by omega : P.p j r < a+1),ini _ (by omega),w.fix _ lo]
    rw [move_ge (by omega : a+1 ≤ P.p j r),late _ (by omega)]
  rw [tgt]
  exact w.hit jh _

theorem Span.duplicate (w : Span P a z) (mp : P.Marked) (ha : a ≤ p) (hp : p < z)
    (e : Slot Q P a h p a) (eq : Q.take p = P.take p) : Q ≈ʳ P := by
  obtain ⟨X,f,d,x⟩ := w.reserve mp ha hp
  obtain ⟨_,g⟩ := d.embed e eq
  exact ⟨(g.rank d.mp).trans x.1, e.back.toEmb.rank
    (e.marked mp (by rw [eq];exact mp.take _))⟩

theorem Span.insert (w : Span P a z) (mp : P.Marked) (ha : a ≤ p) (hp : p < z) :
    (P.take p).insert P a ≈ʳ P := by
  have le := w.le
  have eq : (P.take p).n = p := Nat.min_eq_left (by omega)
  have e := insert_slot (take_pre_of_le P ha) (by omega : a ≤ P.n)
  have u := ((P.take p).insert_pre P a).take_eq
  rw [eq] at e u
  exact w.duplicate mp ha hp e u

end BM.Table
