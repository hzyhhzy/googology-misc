import BMAdvance
/-!
Reference states and runs. The invariant need not be computed.
Its only purpose is to prove the next rewrite legal and the whole
unguarded reference iteration terminating.
-/
namespace BM.Table
set_option autoImplicit false
variable {h n m i j k W : Nat} {P Q X Y O U V : Table h} {sparse fixed : Bool}


structure Ready (O P : Table h) : Prop where
  book : ∃ e f, Book P e f
  colors : ∃ c L, Labels O P c L

theorem Prepared.ready (w : P.Prepared) : Ready P P :=
  ⟨⟨_,_,w.book⟩,⟨_,_,Labels.initial P⟩⟩

theorem Ready.ordinary (w : Ready O P) : P.Ordinary := by
  obtain ⟨_,_,b⟩ := w.book;exact b.ord

theorem Ready.bound (w : Ready O P) : P.n ≤ O.widthBound := by
  obtain ⟨_,_,l⟩ := w.colors;exact l.bound

theorem Ready.next [R : Rank h] (w : Ready O P) (bad : ¬P.Standard) :
    Ready O (P.advance true) ∧ Progress P (P.advance true) := by
  obtain ⟨e,f,book⟩ := w.book
  obtain ⟨c,L,labels⟩ := w.colors
  obtain ⟨_,_,_,_,_,z⟩ := (book.ord.pivot bad).repair book
  exact ⟨⟨z.book book,z.labels labels⟩,z.progress⟩

/-- A finite sequence of genuine steps. In the reference case there is
no width check in either the definition or the executable loop. -/
inductive Steps (fixed : Bool) (W : Nat) : Table h → Table h → Nat → Prop
  | done (P : Table h) : Steps fixed W P P 0
  | step {P Q : Table h} {n : Nat} : ¬P.Standard → (fixed = true ∨ (P.advance fixed).n ≤ W) →
      Steps fixed W (P.advance fixed) Q n → Steps fixed W P Q (n+1)

theorem Steps.standard (w : Steps fixed W P Q n) (s : P.Standard) : P = Q ∧ n = 0 := by
  cases w with
  | done => exact ⟨rfl,rfl⟩
  | step b => contradiction

variable [R : Rank h]

theorem Steps.reference (w : Steps true W P Q n) (s : Ready O P) :
    Ready O Q ∧ P ≈ʳ Q ∧ n + Q.budget O.widthBound ≤ P.budget O.widthBound := by
  induction w with
  | done => exact ⟨s,.refl _,by omega⟩
  | @step X _ _ bad _ _ ih =>
    obtain ⟨r,t⟩ := s.next bad
    obtain ⟨q,e,b⟩ := ih r
    have := t.bigger.budget r.bound
    exact ⟨q,t.sameRank.trans e,by omega⟩

theorem Steps.fast (w : Steps false W P Q n) (o : P.Ordinary) :
    Q.Ordinary ∧ P ≈ʳ Q ∧ n + Q.budget W ≤ P.budget W ∧ (n = 0 ∨ Q.n ≤ W) := by
  induction w with
  | done => exact ⟨o,.refl _,by omega,.inl rfl⟩
  | @step X Q j bad fit tail ih =>
    have l := fit.resolve_left Bool.false_ne_true
    have t := fast_progress o bad
    obtain ⟨ok,eq,bd,u⟩ := ih t.ordinary
    have := t.bigger.budget l
    refine ⟨ok,t.sameRank.trans eq,by omega,.inr ?_⟩
    rcases u with e|h
    · subst j;cases tail;exact l
    exact h

end BM.Table
