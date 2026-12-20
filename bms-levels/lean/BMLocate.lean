import BMGreedy

namespace BM.Table
set_option autoImplicit false
variable {h i j k x y z t n r s : Nat} {P Q A B C S G : Table h}

/-- A finite run of width-preserving lowerings. -/
inductive Fall : Table h → Table h → Prop
| refl (P : Table h) : Fall P P
| step {P Q : Table h} : P.Live → Fall P.lower Q → Fall P Q

namespace Fall

theorem lower (hl : P.Live) : Fall P P.lower := .step hl (.refl _)

theorem trans (ab : Fall A B) (bc : Fall B C) : Fall A C := by
  induction ab with
  | refl => exact bc
  | step hl _ ih => exact .step hl (ih bc)

theorem size (d : Fall A B) : B.n = A.n := by
  induction d with
  | refl => rfl
  | step hl _ ih => exact ih.trans hl.lower_n

theorem old (d : Fall A B) (hi : i < A.n) (r : Nat) : B.p i r = A.p i r := by
  induction d with
  | refl => rfl
  | step hl _ ih => rw [ih (by rw [hl.lower_n]; exact hi),lower_old hi]

theorem drop (d : Fall A B) : B.drop = A.drop := by
  have := d.size
  apply Table.ext (by rw [drop_n,drop_n,this])
  intro i hi hu r _ _
  rw [drop_n] at hu
  rw [drop_p (by omega : i < B.n),drop_p (by omega : i < A.n),d.old (by omega)]

theorem desc (d : Fall A B) : Desc A B := by
  induction d with
  | refl => exact .refl _
  | step hl _ ih => exact hl.lower_desc.trans ih

theorem to_inert (P : Table h) : ∃ Q, Fall P Q ∧ ¬Q.Live := by
  induction hscore : P.score P.n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    by_cases hl : P.Live
    · have l : P.lower.score P.lower.n < k := by
        rw [hl.lower_n,←hscore]
        exact hl.lower_diff.lex.score (Nat.le_refl _)
      obtain ⟨Q,h,e⟩ := ih _ l P.lower rfl
      exact ⟨Q,.step hl h,e⟩
    exact ⟨P,.refl _,hl⟩

end Fall

theorem inert_last (hn : ¬P.Live) (hr : 0 < r) : P.p P.n r = 0 := by
  unfold Live at hn
  exact top_zero (by omega)

theorem inert_eq (len : P.n = Q.n) (e : P.drop = Q.drop) (hp : ¬P.Live) (hq : ¬Q.Live) :
    P = Q := by
  apply Table.ext len
  intro i _ hi r hr _
  rcases Nat.eq_or_lt_of_le hi with hx|hx
  · rw [hx,inert_last hp hr,len,inert_last hq hr]
  rw [← drop_p hx, e, drop_p (by omega : i < Q.n)]

theorem Live.lower_drop (hl : P.Live) : P.lower.drop = P.drop := (Fall.lower hl).drop

variable [R : Rank h]

include R in
theorem Standard.extend_one (hs : P.Standard) :
    ∃ S : Table h, S.Standard ∧ S.n = P.n+1 ∧ S.drop = P := by
  by_cases hx : P = diag h P.n
  · refine ⟨diag h (P.n+1),diag_standard _ _,rfl,?_⟩
    rw [drop,diag_n,diag_take]
    have e : min (P.n+1-1) (P.n+1) = P.n := by omega
    rw [e];exact hx.symm
  have hg := hs.last_gate hx
  let A := P.run.2.expand (P.n+1)
  have hl := hg.live
  have hlen : P.n+1 ≤ A.n := by
    have := Nat.mul_le_mul_left (P.n+1) hl.wpos
    rw [Nat.mul_one] at this
    unfold A
    rw [hl.expand_n]; omega
  have p : Pre P A := hg.pre.trans (expand_pre _ (Nat.le_succ _))
  refine ⟨A.take (P.n+1), (hg.std.expand hl.npos _).take _,?_,?_⟩
  · rw [take_n,Nat.min_eq_left hlen]
  rw [drop,take_n,Nat.min_eq_left hlen,take_take,
    show min (P.n+1) (P.n+1-1) = P.n by omega,p.take_eq]

include R in
theorem live_if_bad (hd : P.drop.Standard) (bad : ¬P.Standard) : P.Live := by
  have hn : 0 < P.n := by
    by_cases e : P.n = 0
    · have eq : P = diag h 0 := Table.ext e (by intro i hi hu; omega)
      exact False.elim (bad (eq ▸ diag_standard _ _))
    omega
  obtain ⟨S,hs,len,dr⟩ := hd.extend_one
  obtain ⟨A,a,b⟩ := Fall.to_inert S
  by_cases hl : P.Live
  · exact hl
  have he : A = P := inert_eq (by rw [a.size,len,drop_n];omega)
    (a.drop.trans dr) b hl
  rw [←he] at bad
  exact False.elim (bad (hs.desc a.desc))

/-- Pick the first prefix failing the reachability test. -/
def failure (P : Table h) : Nat := first (fun i => !(P.take i).standardB) P.n

/-- On the first failing prefix, descend only while the result is
still nonstandard. No bound on prior input length or height is used. -/
def critical (P : Table h) : Table h :=
  if _hl : P.Live ∧ P.lower.standardB = false then P.lower.critical else P
termination_by P.score P.n
decreasing_by
  rw [_hl.1.lower_n]
  exact _hl.1.lower_diff.lex.score (Nat.le_refl _)

structure Critical (P : Table h) : Prop where
  drop : P.drop.Standard
  bad : ¬P.Standard
  live : P.Live
  next : P.lower.Standard

def atFault (P : Table h) := (P.take P.failure).critical

def generator (P : Table h) := P.atFault.lower.run.2

include R in
theorem failure_spec (hbad : ¬P.Standard) :
    0 < P.failure ∧ P.failure ≤ P.n ∧ ¬(P.take P.failure).Standard ∧
      (P.take P.failure).drop.Standard := by
  have hn : 0 < P.n := by
    by_cases e : P.n = 0
    · have eq : P = diag h 0 := Table.ext e (by intro i hi hu; omega)
      exact False.elim (hbad (eq ▸ diag_standard _ _))
    omega
  have hm : (!(P.take P.n).standardB) = true := by
    rw [take_all _ (Nat.le_refl _)]
    cases e : P.standardB with
    | false => rfl
    | true => exact False.elim (hbad (standardB_iff.mp e))
  have hf : P.failure ≠ 0 := ((first.spec (fun i => !(P.take i).standardB) P.n).2.2
      P.n hn (Nat.le_refl _) hm).1
  have hl : P.failure ≤ P.n := first.le _ _
  refine ⟨Nat.pos_of_ne_zero hf,hl,?_,?_⟩
  · have hit := first.hit hf
    intro a
    rw [←standardB_iff] at a
    exact Bool.false_ne_true ((congrArg (!·) a).symm.trans hit)
  rw [drop,take_n,Nat.min_eq_left hl,take_take,Nat.min_eq_right (Nat.sub_le _ _)]
  by_cases hz : P.failure-1 = 0
  · have eq : P.take (P.failure-1) = diag h 0 := Table.ext
      (by rw [take_n,diag_n,hz];omega) (by intro i hi hu;rw [take_n,hz] at hu;omega)
    rw [eq]; exact diag_standard _ _
  have a := first.earlier (Nat.pos_of_ne_zero hz) (show P.failure-1 < P.failure by omega)
  rw [←standardB_iff]
  simpa using a

include R in
theorem critical_spec (hd : P.drop.Standard) (bad : ¬P.Standard) :
    Fall P P.critical ∧ P.critical.Critical := by
  induction P using critical.induct with
  | case1 P e ih =>
    rw [critical, dif_pos e]
    have hn : ¬P.lower.Standard := by rw [←standardB_iff,e.2];decide
    obtain ⟨a,b⟩ := ih (e.1.lower_drop ▸ hd) hn
    exact ⟨.step e.1 a,b⟩
  | case2 P e =>
    rw [critical,dif_neg e]
    have hl := live_if_bad hd bad
    refine ⟨.refl _,hd,bad,hl,?_⟩
    rw [←standardB_iff]
    cases h1 : P.lower.standardB with
    | true => rfl
    | false => exact False.elim (e ⟨hl,h1⟩)

include R in
theorem Critical.gate (a : P.Critical) : Gate P.lower P.lower.run.2 := by
  apply a.next.last_gate
  intro he
  have d := a.live.lower_diff.lex
  rw [he] at d
  exact lex_diag_max _ (Nat.le_of_eq a.live.lower_n.symm) d

include R in
theorem locate_spec (hbad : ¬P.Standard) :
    0 < P.failure ∧ P.failure ≤ P.n ∧ Fall (P.take P.failure) P.atFault ∧
    P.atFault.Critical ∧ Gate P.atFault.lower P.generator := by
  obtain ⟨hf,hl,bad,hd⟩ := failure_spec hbad
  obtain ⟨a,b⟩ := critical_spec hd bad
  exact ⟨hf,hl,a,b,b.gate⟩

end BM.Table
