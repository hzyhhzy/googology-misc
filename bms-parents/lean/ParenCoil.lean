import ParenKin
/-!
Regroup k+1 periods as a single period. Change only the
last controller of the pump, so it points to the initial root.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def coil (P : Table h) (k : Nat) := (P.pump k).weaken P.top P.root

namespace Live
theorem coil_n (l : P.Live) (k : Nat) : (P.coil k).n=P.n+k*P.w := l.pump_n k
theorem coil_top (l : P.Live) (k : Nat) : (P.coil k).top=P.top :=
  weaken_top (by rw [l.pump_n];have := l.lt;omega) l.pos l P.top_le
theorem coil_live (l : P.Live) (k : Nat) : (P.coil k).Live := by
  unfold Live;rw [l.coil_top];exact l
theorem coil_root (l : P.Live) (k : Nat) : (P.coil k).root=P.root :=
  weaken_root (by rw [l.pump_n];have := l.lt;omega) l.pos l P.top_le
theorem coil_w (l : P.Live) (k : Nat) : (P.coil k).w=(k+1)*P.w := by
  have e := (l.coil_live k).root_w
  rw [l.coil_root,l.coil_n] at e
  rw [Nat.add_mul,Nat.one_mul];have := l.root_w;omega
theorem coil_drop (l : P.Live) (k : Nat) : (P.coil k).drop=P.expand k := by
  rw [l.expand];exact ((P.pump k).weaken_common _ _).drop

theorem coil_old (l : P.Live) (hi : i<(P.coil k).n) (r : Nat) :
    (P.coil k).p i r=(P.expand k).p i r := by rw [←l.coil_drop,drop_p hi]

theorem coil_last (l : P.Live) (k : Nat) (lo : r<P.top) :
    (P.coil k).p (P.coil k).n r=move P.root (k*P.w) (P.p P.n r) := by
  rw [coil,weaken_n,weaken_low _ _ lo,l.pump_n,l.pump_copy l.lt (Nat.le_refl _)]

theorem coil_mark (l : P.Live) (mp : P.Marked) (k : Nat) : (P.coil k).Marked := by
  apply (mp.pump l k).aim (by rw [l.pump_n];have := l.lt;omega) l P.top_le
  have p := l.pump k
  have c := (mp.pump l k).mono (Nat.le_refl _) (.one _ (P.pump k).top (P.pump k).n)
    (by rw [l.pump_top];omega : P.top-1≤(P.pump k).top)
  rw [←p.root_eq,l.pump_root] at c
  exact c.trans (l.pump_ret mp (by have : 0<P.top := l;omega) k)

theorem coil_size (l : P.Live) (k j : Nat) :
    ((P.coil k).expand j).n=(P.expand (k+j*(k+1))).n := by
  rw [(l.coil_live _).expand_n,l.coil_n,l.coil_w,l.expand_n,Nat.add_mul k (j*(k+1)),Nat.mul_assoc]
  have := l.npos
  omega

theorem period_at (l : P.Live) (_hj : j≤k) (ha : P.root<a)
    (hu : a+j*P.w≤(P.expand k).n) (r : Nat) :
    (P.expand k).p (a+j*P.w) r=move P.root (j*P.w) ((P.expand k).p a r) := by
  have f := l.period (k:=k) (Nat.zero_le j) (by omega : 0<a-P.root)
    (by omega) r
  simpa only [Nat.zero_mul,Nat.add_zero,show P.root+j*P.w+(a-P.root)=a+j*P.w by omega,
    Nat.add_sub_cancel_left,Nat.add_sub_of_le (Nat.le_of_lt ha)] using f

theorem coil_step (l : P.Live) (k j : Nat) :
    (P.coil k).expand j=P.expand (k+j*(k+1)) := by
  have c := l.coil_live k
  have w := l.coil_w k
  have n := l.coil_n k
  have ro := l.coil_root k
  have p := P.expand_pre (by omega : k≤k+j*(k+1))
  have ln := l.coil_size k j
  have o : ∀ ⦃x⦄, x<(P.coil k).n → ∀ r,
      (P.coil k).p x r=(P.expand (k+j*(k+1))).p x r := by
    intro x hx r
    rw [l.coil_old hx,p.eq (by rw [←l.coil_drop,drop_n];omega : x≤(P.expand k).n)]
  refine Table.ext ln ?_
  intro x _ hx r _ _
  by_cases old : x<(P.coil k).n
  · rw [expand_old old,o old]
  obtain ⟨v,a,hv,ra,an,rfl⟩ := c.block (Nat.le_trans (Nat.le_of_lt c.lt) (by omega)) hx
  rcases Nat.eq_or_lt_of_le ra with e|gt
  · subst a
    cases v with
    | zero => rw [Nat.zero_mul,Nat.add_zero] at old;exact False.elim (old c.lt)
    | succ v =>
      rw [c.head_succ] at hx ⊢
      by_cases low : r<P.top
      · rw [c.seam_low hv (by rw [l.coil_top];exact low),l.coil_last k low,ro,w,
          ←Nat.mul_assoc,l.period_at (by
            have := Nat.mul_le_mul_right (k+1) hv
            rw [Nat.add_mul,Nat.one_mul] at this;omega)
            (by have := l.lt;omega : P.root<(P.coil k).n)
            (by rw [←ln,Nat.mul_assoc,←w];exact hx),n,
          l.seam_low (by rw [Nat.mul_add,Nat.mul_one];omega) low]
      have h : P.top≤r := by omega
      rw [c.seam_high hv (by rw [l.coil_top];exact h),o c.lt,ro,n,w,←Nat.mul_assoc,
        Nat.add_assoc,←Nat.add_mul,l.seam_high
          (by have := Nat.mul_le_mul_right (k+1) hv
              rw [Nat.add_mul,Nat.one_mul] at this;omega) h,
        expand_old l.lt]
  rw [c.expand_copy gt an hv,o an,ro,w,←Nat.mul_assoc]
  exact (l.period_at (by have := Nat.mul_le_mul_right (k+1) hv;omega)
    (by omega : P.root<a) (by rw [←ln,Nat.mul_assoc,←w];exact hx) r).symm

theorem coil_eq [R : Rank h] (l : P.Live) (k : Nat) : P.coil k ≈ʳ P := by
  constructor
  · apply Weak.of_terms
    intro j _
    rw [l.coil_step];exact expand_below l.npos _
  apply Weak.of_terms
  intro j _
  have e := Nat.mul_le_mul_left j (by omega : 1≤k+1)
  rw [Nat.mul_one] at e
  exact (P.expand_desc_expand (by omega : j≤k+j*(k+1))).weak.thenBelow
    (by rw [←l.coil_step];exact expand_below (l.coil_live k).npos _)

end Live
end BM.Table
