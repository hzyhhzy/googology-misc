import BMCycleRank
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Live.referenced (l : P.Live) (hi : P.n < i) (hv : i ≤ (P.expand k).n)
    (hp : (P.expand k).p i r < P.n) : (P.expand k).p i r < P.root := by
  have e := l.period_first (by omega : 0 < i-P.n) (by omega : P.n+(i-P.n) ≤ (P.expand k).n) r
  rw [Nat.add_sub_of_le (Nat.le_of_lt hi)] at e
  rw [e] at hp ⊢
  have := l.root_w
  by_cases e : (P.expand k).p (P.root + (i-P.n)) r < P.root
  · rw [move_lt e];exact e
  rw [move_ge (Nat.le_of_not_gt e)] at hp;omega

theorem Live.seam_slide (l : P.Live) (mp : P.Marked) (k : Nat) :
    Slide P.lower (P.pump k).lower P.n (k*P.w) P.top := by
  have hk := l.pump k
  have ht := l.pump_top k
  have hn := l.pump_n k
  refine ⟨l.npos,Nat.le_of_eq l.lower_n.symm,by rw [l.lower_n,hk.lower_n,hn],?_,?_,?_,?_⟩
  · intro i r he
    rcases he with lt | ⟨rfl,lo⟩
    · rw [lower_old (by omega : i < (P.pump k).n),lower_old lt,Table.pump_old lt]
    by_cases hz : k=0
    · subst k;rfl
    have := Nat.mul_pos (Nat.pos_of_ne_zero hz) l.wpos
    rw [lower_old (by omega : P.n < (P.pump k).n),l.lower_last,seam,if_pos lo]
    have z := l.expand_seam (Nat.pos_of_ne_zero hz) r
    rw [l.expand,drop_p (by omega : P.n < (P.pump k).n),seam,if_pos lo] at z
    exact z
  · intro r hr
    rw [←hn,hk.lower_last,l.lower_last,seam,seam,ht,if_neg (Nat.not_lt.mpr hr),
      if_neg (Nat.not_lt.mpr hr),l.pump_root,l.pump_head k _ hr]
  · intro r hr
    have e := l.head_path mp hr (by omega : 1 ≤ k+1) (Nat.le_refl _)
    rw [l.head_succ,Nat.one_mul,l.root_w,←l.expand_add] at e
    exact e.cut (hk.lower_pre (Nat.succ_pos _)) (by rw [hk.lower_n,hn];omega)
  intro i hi hv
  rw [l.lower_n] at hv
  omega

end BM.Table
