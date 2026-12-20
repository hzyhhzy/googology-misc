import BMHeadRank
/-! After one lowering the exceptional last address of a split has
disappeared. The entire new prefix is a literal one-column insertion. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Twin.lower_clone (w : Twin P Q a s) (l : P.Live) :
    Clone P.lower Q.lower a s := by
  have h := w.live l
  have len := w.len
  have hi := w.lt
  refine ⟨w.pos,by rw [l.lower_n];omega,by rw [h.lower_n,l.lower_n,len],?_,?_,?_⟩
  · intro i hv r
    rw [lower_old (by omega : i < Q.n),lower_old (by omega : i < P.n),w.old hv]
  · intro r hr
    rw [lower_old (by omega : a+1 < Q.n),lower_old hi,w.tip _ hr]
  intro i ha hv r hr
  rw [l.lower_n] at hv
  rcases Nat.eq_or_lt_of_le hv with eq|lt
  · subst i
    rw [←len,h.lower_last,l.lower_last,seam,seam,w.tops]
    by_cases lo : r < P.top
    · rw [if_pos lo,if_pos lo,w.low hr lo]
    rw [if_neg lo,if_neg lo,w.root l]
    rcases Nat.lt_trichotomy P.root a with lt|eq|gt
    · rw [if_neg (show ¬P.Except a s from fun e => Nat.ne_of_lt lt e.1),move_lt lt,
        w.old (Nat.le_of_lt lt),move_lt (Nat.lt_trans (P.lt l.pos _) lt)]
    · rw [eq,move_lt (P.lt w.pos _)]
      split
      · rw [w.old (Nat.le_refl _)]
      rename_i e
      rw [move_self,w.tip r hr,if_neg (by unfold Except at e;omega : ¬r ≤ s)]
    rw [if_neg (show ¬P.Except a s from fun e => Nat.ne_of_gt gt e.1),
      move_ge (Nat.le_of_lt gt),w.copy gt l.lt r hr]
  rw [lower_old (by omega : i+1 < Q.n),lower_old lt,w.copy ha lt r hr]

theorem Image.clone (w : Image P Q a s f) (c : Clone Q U a s) :
    Image P U a s (move a 1 ∘ f) := by
  have g := c.slide
  have ret : ∀ ⦃i r⦄, i ≤ Q.n → r < s → Chain Q r i a → Chain U r (move a 1 i) a := by
    intro i r hi hr p
    have h := g.emb.path hi p
    rw [move_self] at h
    exact h.trans (g.low (by omega))
  refine ⟨w.pos,w.anchor,by rw [Function.comp_apply,w.last,move_ge c.le,c.len],
    fun _ _ h h' => move_mono (w.mono h h'),fun _ h => by
      rw [Function.comp_apply,w.old h,move_lt h],
    fun _ hr => ret (w.size w.anchor) hr (w.touch hr),?_⟩
  intro i r hi hr
  rcases w.edge hi hr with p | ⟨eq,e,hs,a,h⟩
  · exact .inl (g.emb.path (w.size hi) p)
  exact .inr ⟨eq,e,hs,a,ret (w.size hi) hs h⟩

end BM.Table
