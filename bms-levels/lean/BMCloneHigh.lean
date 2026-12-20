import BMClone
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

namespace Clone

theorem high_fit (c : Clone P Q a t) (pre : Pre P U) (mu : U.Marked)
    (hl : U.Live) (cut : U.root = a) (high : t < U.top) :
    ∃ f, Emb Q U.turn f := by
  subst a
  let F := move (U.root+1) (U.w-1)
  have hn : (Q.take (U.root+1)).n = U.root+1 :=
    Nat.min_eq_left (by have := c.le;rw [c.len];omega)
  have hw := hl.root_w
  have hp := hl.wpos
  have last : F (U.root+1) = U.n := by unfold F;rw [move_self];omega
  have old : ∀ i, i ≤ U.root → F i = i := fun _ hi => move_lt (by omega) _
  have bg : Emb (Q.take (U.root+1)) U.turn F := by
    refine ⟨old _ (Nat.zero_le _),by rw [hn,last,turn_n];omega,fun hij _ => move_mono hij,?_⟩
    intro i hi r hr
    rw [hn] at hi
    rw [Q.take_p hi]
    by_cases e : i ≤ U.root
    · rw [old _ e,old _ (Nat.le_trans (Q.le _ _) e),c.old e,
        pre.eq (Nat.le_trans e c.le),←turn_old (Nat.lt_of_le_of_lt e hl.lt)]
      exact .one _ _ _
    rw [show i=U.root+1 by omega,last,c.tip _ hr]
    split
    · rename_i l
      rw [old _ (Nat.le_refl _)]
      exact hl.turn_ret mu (by omega)
    rw [old _ (P.le _ _),pre.eq c.le]
    exact hl.turn_root_chain mu _
  have up := (hl.slide mu).emb.pre pre
  refine ⟨_,c.rebase.combine bg up ?_ ?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with e|e
    · subst i
      rw [move_self,last,move_self,hw]
    rw [move_lt e,old _ (Nat.le_of_lt e),move_lt e]
  intro _
  rw [last,move_ge (by omega)]
  omega

variable [R : Rank h]

theorem high (c : Clone P Q a t) (pre : Pre P U) (mu : U.Marked)
    (hl : U.Live) (cut : U.root = a) (high : t < U.top) : Q ≼ʳ U := by
  obtain ⟨_,e⟩ := c.high_fit pre mu hl cut high
  exact (e.rank (mu.turn hl)).trans hl.turn_eq.1

theorem high_last (c : Clone P Q a t) (mp : P.Marked)
    (hl : P.Live) (cut : P.root = a) (high : t < P.top) : Q ≼ʳ P :=
  c.high (Pre.refl _) mp hl cut high

theorem cap_high (c : Clone P Q a t) (mp : P.Marked) (hs : t < s) (hh : s ≤ h) :
    Q.cap (a+1) s ≼ʳ P.cap a s := by
  have ha : a ≤ (P.take a).n := Nat.le_of_eq (Nat.min_eq_left c.le).symm
  have hp := c.pos
  apply (c.cap (Nat.le_refl _) c.le hh).high_last ((mp.take a).pulse ha hh)
    (pulse_live hp ha (by omega) hh) (pulse_root hp ha (by omega) hh)
  rw [Table.cap,pulse_top hp ha hh]
  exact hs

end Clone
end BM.Table
