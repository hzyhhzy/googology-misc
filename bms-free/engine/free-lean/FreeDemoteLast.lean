import FreeDemoteTurn
/-! Align the controlling columns, or lower the upper endpoint strictly. -/
namespace BM.Table.Free.Demotion
set_option autoImplicit false
variable {r u w a b i j k s t x y d e : Nat}
variable {P Q : Table (r+1)}
variable {R C : Nat → Nat → Prop}

theorem by_high (p : 0 < P.p P.n (r+1)) : P.top = r+1 :=
  P.control_unique (.inr (by omega)) (fun _ h => P.above h _)

theorem by_next (b : P.p P.n (r+1) = 0) (p : 0 < P.p P.n r) : P.top = r := by
  refine P.control_unique (.inr (by omega)) ?_
  intro t h
  rcases Nat.eq_or_lt_of_le h with he|gt
  · rw [←he];exact b
  exact P.above gt _

theorem Cert.split (z : Cert P Q R C) (l : P.Live) :
    Aligned P Q ∨
    (P.p P.n (r+1) = 0 ∧ Q.p Q.n (r+1) = 0 ∧
      P.p P.n r < Q.p Q.n r ∧ (0 < P.p P.n r → R (P.p P.n r) (Q.p Q.n r))) := by
  have m : Cell R C (P.p P.n r) (P.p P.n (r+1)) (Q.p Q.n r) (Q.p Q.n (r+1)) := by
    rw [←z.size]
    exact z.cell (Nat.le_refl _)
  rcases m with ⟨eq,f⟩|⟨p,e,j,_⟩
  · by_cases g : 0 < P.p P.n (r+1)
    · have a := by_high g
      have b := by_high (show 0 < Q.p Q.n (r+1) by omega)
      have t : Q.Live := by rw [Live,b];omega
      exact .inl ⟨l,t,by rw [l.root_eq,t.root_eq,a,b,eq],.inl (by omega)⟩
    by_cases d : P.p P.n r < Q.p Q.n r
    · exact .inr ⟨by omega,by omega,d,f⟩
    have f' : P.p P.n r = Q.p Q.n r := by
      by_cases k : 0 < P.p P.n r
      · have := z.safe.le (f k);omega
      omega
    have same : ∀ s, 0 < s → P.p P.n s = Q.p Q.n s := by
      intro s hs
      rcases Nat.lt_trichotomy s r with h|h|h
      · rw [←z.size];exact z.low (Nat.le_refl _) s hs h
      · rwa [h]
      rcases Nat.eq_or_lt_of_le h with k|k
      · rw [←k];exact eq
      rw [P.above k,Q.above k]
    have p := l.pos
    rw [l.root_eq] at p
    have e : Q.top = P.top := by
      refine Q.control_unique (.inr ?_) ?_
      · rw [←same _ l];omega
      intro t ht
      rw [←same t (by omega),top_zero ht]
    have t : Q.Live := by rw [Live,e];exact l
    exact .inl ⟨l,t,by rw [l.root_eq,t.root_eq,e,same _ l],.inl e.symm⟩
  have a := by_high p
  have b := by_next e (show 0 < Q.p Q.n r by omega)
  have t : Q.Live := by rw [Live,b];exact z.row
  exact .inl ⟨l,t,by rw [l.root_eq,t.root_eq,a,b,j],.inr ⟨a,b⟩⟩

def eraseTop (Q : Table (r+1)) : Table (r+1) where
  n := Q.n
  p i s := if i = Q.n ∧ s = r+1 then 0 else Q.p i s
  base i := by simp
  bound := by
    intro i s hs h
    split at h
    · contradiction
    rename_i e
    rw [if_neg e]
    exact Q.bound hs h

theorem erase_thin (Q : Table (r+1)) : Thin (eraseTop Q) Q id := by
  refine Thin.ofEdges rfl (Nat.le_refl _) (fun h _ => h) ?_
  intro i hi s hs hp
  simp only [eraseTop,id_eq] at hp ⊢
  split <;> simp_all

def Short (R : Nat → Nat → Prop) (n : Nat) (a b : Nat) : Prop := R a b ∧ b < n

theorem Cert.last {T : Table (r+1)} (z : Cert P Q R C)
    (wt : T.n = Q.n) (h : P.p P.n (r+1) = 0) (g : T.p T.n (r+1) = 0)
    (before : ∀ {i}, i < Q.n → ∀ s, T.p i s = Q.p i s)
    (low : ∀ s, 0 < s → s < r → T.p T.n s = Q.p Q.n s)
    (step : 0 < P.p P.n r → R (P.p P.n r) (T.p T.n r)) :
    Cert P T (Short R Q.n) (Short C Q.n) := by
  have n := z.size
  refine ⟨z.row,by omega,⟨fun l => z.safe.le l.1,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro a b m ab _
    have bq := m.2
    rw [before bq]
    exact ⟨z.safe.down m.1 ab (by omega),Nat.lt_of_le_of_lt (Q.le _ _) bq⟩
  · intro a i hi m e
    have lt : i < Q.n := by
      by_cases v : i = T.n
      · rw [v,g] at e;omega
      omega
    rw [before lt] at e m
    exact ⟨z.safe.up (by omega) m.1 e,lt⟩
  · intro a b m
    have t := z.strong m.1
    exact ⟨⟨t.1,m.2⟩,t.2⟩
  · intro a b m hb v
    rw [before m.2] at v
    exact ⟨z.next m.1 hb v,Nat.lt_of_le_of_lt (P.le _ _) m.2⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with v|v
    · rw [v,n,←wt,g];simp
    have t := Q.le i (r+1)
    rw [before (by omega : i < Q.n),before (by omega : Q.p i (r+1) < Q.n)]
    exact z.closed hi
  · intro i hi s hs l
    rw [z.low hi s hs l]
    rcases Nat.eq_or_lt_of_le hi with v|v
    · rw [v,n,←wt,low _ hs l,wt]
    exact (before (by omega) _).symm
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with v|v
  · have f : T.p P.n (r+1) = 0 := by rw [n,←wt,g]
    refine .inl ⟨by rw [v,h,f],?_⟩
    intro p
    rw [v] at p ⊢
    have p0 : 0 < P.n := Nat.lt_of_lt_of_le p (P.le _ _)
    have e : P.n = T.n := by omega
    exact ⟨by simpa only [←e] using step p, by have := T.lt p0 r;omega⟩
  have v' : i < Q.n := by omega
  rw [before v',before v']
  exact (z.cell hi).restrict
    (fun t => ⟨t,Nat.lt_of_le_of_lt (Q.le _ _) v'⟩)
    (fun t => ⟨t,Nat.lt_of_le_of_lt (P.le _ _) v'⟩)

theorem Cert.lower (z : Cert P Q R C)
    (h : P.p P.n (r+1) = 0) (g : Q.p Q.n (r+1) = 0)
    (ab : P.p P.n r < Q.p Q.n r) (safe : 0 < P.p P.n r → R (P.p P.n r) (Q.p Q.n r)) :
    Q.Live ∧ Cert P (eraseTop Q.lower) (Short R Q.n) (Short C Q.n) := by
  have t := by_next g (show 0 < Q.p Q.n r by omega)
  have l : Q.Live := by rw [Live,t]; exact z.row
  have n := l.lower_n
  refine ⟨l,z.last n h ?_ ?_ ?_ ?_⟩
  · simp [eraseTop]
  · intro i e s
    simp only [eraseTop,n,if_neg (show ¬(i = Q.n ∧ s = r+1) by omega)]
    exact lower_old e s
  · intro s hs le
    simp only [eraseTop,n,if_neg (show ¬(True ∧ s = r+1) by omega)]
    rw [l.lower_last,seam,t,if_pos le]
  intro p
  simp only [eraseTop,n,if_neg (show ¬(True ∧ r = r+1) by omega)]
  rw [l.lower_last,seam,t,if_neg (Nat.lt_irrefl r),l.root_eq,t]
  exact z.safe.down (safe p) ab (Q.le _ _)

end BM.Table.Free.Demotion
