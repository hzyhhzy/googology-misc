import BMRepeatTurn
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

theorem Repeat.drop (w : P.Repeat Q a p) (hl : ¬Q.Live) :
    P.drop.Repeat Q.drop a p := by
  have ht := w.active
  have n : p+1 < Q.n := by
    by_cases e : p+1 = Q.n
    · have f := (w.entered.next (by have := w.lenpos;omega)).le
      rw [e,inert_last hl (by omega : 0 < 1)] at f
      omega
    omega
  have := w.size
  have := w.nt
  refine ⟨w.toSlot.drop w.nt,w.markQ.take _,w.lenpos,by rw [drop_n];omega,?_,?_⟩
  · rw [take_drop (by omega : p < P.n),take_drop w.active,w.equal]
  exact w.entered.same fun _ _ hu => drop_p (by omega) _

theorem Repeat.pumped (w : P.Repeat Q a p) (hl : Q.Live) (e : Q.Reg a p)
    (k : Nat) :
    Path (fun X Y => ∃ a p, Repeat X Y a p) (P.pump k).lower (Q.pump k).lower := by
  have init : Path Stable P Q := .one ⟨_,_,w,e⟩
  have adv : ∀ X Y : Table h, Stable X Y → Y.Live → X.Live ∧ Path Stable X.turn Y.turn := by
    rintro X Y ⟨a,p,w,d⟩ m
    exact ⟨w.live w.nt m,w.steps m d⟩
  have l := init.pump Live hl (fun _ e => e.turn) adv k
  refine (l.map_right Table.lower Live (hl.pump k) ?_).2
  rintro X Y ⟨a,p,w,d⟩ m
  exact ⟨w.live w.nt m,.one ⟨_,_,w.lower m d⟩⟩

theorem duplicate (hq : Q.Marked) (hp : a < p) (he : p < Q.n)
    (ent : Chain Q 1 (p+1) (a+1)) :
    ((Q.take p).insert Q a).Repeat Q a p := by
  have d := insert_slot (take_pre_of_le Q (Nat.le_of_lt hp)) (by omega)
  have h := ((Q.take p).insert_pre Q a).take_eq
  have f : (Q.take p).n = p := Nat.min_eq_left (Nat.le_of_lt he)
  rw [f] at d h
  exact ⟨d,hq,hp,he,h,ent⟩

variable [R : Rank h]

theorem Repeat.rank (w : P.Repeat Q a p) : P ≈ʳ Q := by
  refine ⟨?_,w.back.toEmb.rank w.markP⟩
  induction Q using (Below.wellFounded h).induction generalizing P a p with
  | h Q ih =>
    have hn := w.nt
    by_cases hl : Q.Live
    · have hp := w.live hn hl
      by_cases reg : Q.Reg a p
      · apply Weak.of_terms
        intro k _
        have path := w.pumped hl reg k
        have lt := (hl.pump k).lower_below.thenWeak (hl.pump_eq k).1
        have f := path.bound id lt (by
          rintro X Y ⟨a,p,d⟩ u
          exact ih Y u d)
        rw [hp.expand]
        have ext : Pre (P.pump k).drop (P.pump k).lower := by
          refine ⟨by rw [drop_n,(hp.pump k).lower_n];omega,?_⟩
          intro i hi r
          rw [drop_n] at hi
          have := (hp.pump k).npos
          rw [drop_p (by omega : i < (P.pump k).n),lower_old (by omega : i < (P.pump k).n)]
        exact ext.desc.weak.thenBelow f
      rw [w.exceptional reg]
      exact hl.turn_eq.1
    have np : ¬P.Live := fun e => hl (w.flip.live (by have := w.size;omega) e)
    have lt := (drop_step (by omega : 0 < Q.n)).below
    apply Weak.of_terms
    intro k _
    rw [inert np]
    exact (ih _ lt (w.drop hl)).thenBelow lt

end BM.Table
