import BMMaskTerm
/-! A finite chain of high-control lowerings, followed by one
sufficiently large term. The same construction is needed twice:
with the original anchor, and later with a temporary low cap. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


inductive Offer : Table h → Table h → Nat → Nat → Prop
  | direct {P X : Table h} {s k} (hi : s < P.top) (hk : 0 < k)
      (eq : X.take P.n = P.lower) (path : Desc (P.expand k) X) : Offer P X s k
  | lower {P X : Table h} {s k} (hi : s < P.top)
      (next : Offer P.lower X s k) : Offer P X s k

theorem Offer.pos (w : Offer P X s k) : 0 < k := by
  induction w with
  | direct _ h => exact h
  | lower _ _ ih => exact ih

theorem Offer.high (w : Offer P X s k) : s < P.top := by
  cases w with
  | direct h | lower h => exact h

theorem Offer.live (w : Offer P X s k) : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) w.high

theorem Offer.restrict (w : Offer P X s k) (ha : P.n ≤ b) : Offer P (X.take b) s k := by
  induction w with
  | direct hi hk eq path =>
    exact .direct hi hk (by rw [take_take,Nat.min_eq_right ha];exact eq) (path.trans (desc_take _ b))
  | lower hi _ ih =>
    have l : 0 < _ := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    exact .lower hi (ih (by rw [Live.lower_n l];exact ha))

theorem Stage.offer [R : Rank h] (w : Stage P C G d) (e : C.n = G.root+d*G.w)
    (hk : G.n ≤ k) : Offer (P.quotient G d) G G.top k := by
  rw [w.front e]
  have c := w.toOrbit
  have o := w.input
  have u := w.steps
  clear w
  induction u with
  | refl =>
    obtain ⟨_,_,df⟩ := c.base.head_up e
    have a := c.base.head_ready e
    refine .direct (by rw [a.top (c.high e)];exact c.high e) (by have := c.live.npos;omega)
      (by rw [raise_n,c.head_lower e]) (a.ordinary.go c.std df.lex _ hk)
  | @step X Y l st ih =>
    have w : Stage X Y G d := ⟨c,o,.step l st⟩
    have ht := (w.through e).1
    have z := w.head_ready e
    apply Offer.lower (by rw [z.top ht];exact ht)
    rw [z.commute ht]
    exact ih e c o.lower

theorem Mask.slide (w : Mask P Q s f) (e : Slide Q U u d m)
    (ok : Safe Q.n s m u) : Mask P U s (move u d ∘ f) := by
  have hu := e.le
  refine ⟨w.toEmb.comp e.emb,by rw [Function.comp_apply,w.last,move_ge hu,e.len],?_⟩
  intro r hr
  rw [e.len,e.row hu (Nat.le_refl _) (by
    intro h;exact Nat.le_trans (ok.limit e.pos h.symm) (Nat.le_of_lt hr)),w.exact hr]
  rfl

theorem Offer.rank [R : Rank h] (w : Offer P X s k) (mp : P.Marked)
    (mq : Q.Marked) (mv : V.Marked) (reb : Rebase X V P.n Q.n f)
    (m : Mask P Q s f) (v : Mask (X.take P.n) (V.take Q.n) s f)
    (same : SameLow (V.take Q.n) Q s) : V ≼ʳ Q.expand k := by
  induction w generalizing Q with
  | direct hi hk eq path =>
    rw [eq] at v
    exact m.supply hi mp mq mv reb eq v same hk path
  | @lower P X s k hi wn ih =>
    have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have hl := m.live l m.last
    obtain ⟨up,last⟩ := m.first hi mq
    let T := P.lower.clad Q.lower s f
    have mt := up.clad_marked last s mp.lower_table mq.lower_table
    have lo : SameLow T Q s := (P.lower.clad_low Q.lower s f).trans
      (hl.low_common (by rw [m.top hi];exact hi))
    have low : V ≼ʳ T.expand k :=
      ih mp.lower_table mt (by rw [l.lower_n,lo.len];exact reb)
      (up.clad_mask last _) (by rw [l.lower_n,lo.len];exact v)
        (by rw [lo.len];exact same.trans lo.flip)
    have z : T.Live := (up.clad_mask last s).live wn.live last
    have pos := wn.pos
    exact low.trans (((expand_desc z.npos _).weak.trans
      ((up.clad_emb last s).rank mq.lower_table)).trans (hl.lower_pre pos).desc.weak)

end BM.Table
