import FreeGuardRank
/-! Several rows at once, and an arbitrary strictly increasing position map. -/
namespace BM.Table.Free.Guard
set_option autoImplicit false
variable {h r a b i j k s : Nat} {P Q T : Table h} {f : Nat → Nat}

theorem Link.transfer (z : Link Q r a b) (n : T.n = Q.n)
    (e : ∀ i s, r ≤ s → T.p i s = Q.p i s) : Link T r a b := by
  rcases z with v|v|⟨M,t,d,c⟩
  · exact .inl v
  · exact .inr (.inl v)
  have l := d.lt
  refine .inr (.inr ⟨M,t,⟨d.zero,d.pos,by omega,d.pre,fun v => d.pin (by omega),?_⟩,c⟩)
  intro i pi ni used
  have z : i < Q.n ∨ r < Q.top := by
    rcases used with u|u
    · exact .inl (by omega)
    have g : T.Live := by rw [Live];omega
    have same := top_eq (Q := Q) g (fun s v => by rw [e _ _ (by omega),n])
    exact .inr (by omega)
  apply M.read (d.good pi (by omega) z)
  intro s rs _
  simp only [Function.comp_apply,e _ _ rs]

def mix (P Q : Table h) (n : P.n = Q.n) (k : Nat) : Table h where
  n := Q.n
  p i s := if s ≤ k then P.p i s else Q.p i s
  base i := by simp
  bound := by
    intro i s ps ne
    split at ne
    · rename_i e
      rw [if_pos e,←n]
      exact P.bound ps ne
    rename_i e
    rw [if_neg e]
    exact Q.bound ps ne

theorem step (n : P.n = Q.n)
    (d : ∀ {i}, i ≤ P.n → ∀ r, 0 < r → Link Q r (P.p i r) (Q.p i r)) (s : Nat) :
    Cert (mix P Q n (s+1)) (mix P Q n s) (s+1) := by
  refine ⟨by omega,rfl,?_,?_⟩
  · intro i hi r _ ne
    simp only [mix]
    split <;> split <;> first | rfl | omega
  intro i hi
  change i ≤ Q.n at hi
  have v := d (by omega : i ≤ P.n) (s+1) (by omega)
  change Link (mix P Q n s) (s+1) (if s+1 ≤ s+1 then P.p i (s+1) else _) (if s+1 ≤ s then _ else Q.p i (s+1))
  rw [if_pos (Nat.le_refl _),if_neg (by omega : ¬s+1 ≤ s)]
  apply v.transfer (T:=mix P Q n s) rfl
  intro x u hu
  exact if_neg (by omega : ¬u ≤ s)

theorem rows [Rank h] (n : P.n = Q.n)
    (d : ∀ {i}, i ≤ P.n → ∀ r, 0 < r → Link Q r (P.p i r) (Q.p i r)) :
    P ≼ʳ Q := by
  have inv : ∀ k, mix P Q n k ≼ʳ Q := by
    intro k
    induction k with
    | zero =>
      have v : mix P Q n 0 = Q := by
        apply Table.ext (A:=mix P Q n 0) (B:=Q) rfl
        intro _ _ _ s g _
        exact if_neg (by omega : ¬s ≤ 0)
      rw [v];exact Weak.refl _
    | succ k ih => exact (step n d k).rank.trans ih
  have v : P = mix P Q n h := by
    apply Table.ext (A:=P) (B:=mix P Q n h) n
    intro _ _ _ s _ le
    exact (if_pos le).symm
  exact v.symm ▸ inv h

structure Cover (P Q : Table h) (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  size : f P.n ≤ Q.n
  mono : ∀ {i j}, i < j → j ≤ P.n → f i < f j
  link : ∀ {i}, i ≤ P.n → ∀ r, 0 < r → Link Q r (f (P.p i r)) (Q.p (f i) r)

theorem Cover.weak (d : Cover P Q f) (le : i ≤ j) (hn : j ≤ P.n) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le le with h|h
  · rw [h];exact Nat.le_refl _
  exact Nat.le_of_lt (d.mono h hn)

theorem Cover.unique (d : Cover P Q f) (hi : i ≤ P.n) (hj : j ≤ P.n)
    (e : f i = f j) : i = j := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · have := d.mono a hj;omega
  · exact a
  have := d.mono a hi;omega

noncomputable def atSlot (P : Table h) (f : Nat → Nat) (i s : Nat) : Nat := by
  classical
  exact if e : ∃ j, j ≤ P.n ∧ f j = i then f (P.p e.choose s) else 0

theorem atSlot_spec (P : Table h) (f : Nat → Nat) (i s : Nat) :
    (∃ j, j ≤ P.n ∧ f j = i ∧ atSlot P f i s = f (P.p j s)) ∨
    (¬(∃ j, j ≤ P.n ∧ f j = i) ∧ atSlot P f i s = 0) := by
  unfold atSlot
  split
  · rename_i e
    exact .inl ⟨_,e.choose_spec.1,e.choose_spec.2,rfl⟩
  rename_i e
  exact .inr ⟨e,rfl⟩

noncomputable def pad (d : Cover P Q f) : Table h where
  n := Q.n
  p i s := if s = 0 then i-1 else atSlot P f i s
  base _ := by simp
  bound := by
    intro i s ps ne
    rw [if_neg (by omega : s ≠ 0)] at ne ⊢
    rcases atSlot_spec P f i s with ⟨j,hj,rfl,e⟩|⟨_,e⟩
    · have g : P.p j s ≠ 0 := by intro u;rw [e,u,d.zero] at ne;contradiction
      have b := P.bound ps g
      rw [e]
      exact ⟨Nat.le_trans (d.weak hj (Nat.le_refl _)) d.size,b.2.1,d.mono b.2.2 hj⟩
    contradiction

theorem Cover.rank [Rank h] (d : Cover P Q f) : P ≼ʳ Q := by
  have v : Thin P (pad d) f := by
    refine Thin.ofEdges d.zero d.size (fun l n => d.mono l n) ?_
    intro i hi r pr _
    simp only [pad,if_neg (Nat.ne_of_gt pr)]
    rcases atSlot_spec P f (f i) r with ⟨j,hj,e,w⟩|⟨g,_⟩
    · rw [w,d.unique hj hi e]
    exact (g ⟨i,hi,rfl⟩).elim
  apply v.rank.trans
  apply rows (P:=pad d) (Q:=Q) rfl
  intro i _ r pr
  simp only [pad,if_neg (Nat.ne_of_gt pr)]
  rcases atSlot_spec P f i r with ⟨j,hj,rfl,e⟩|⟨_,e⟩
  · rw [e]
    exact d.link hj r pr
  exact .inl e

end BM.Table.Free.Guard

#print axioms BM.Table.Free.Guard.Cover.rank
