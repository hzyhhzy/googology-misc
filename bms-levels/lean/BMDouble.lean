import BMCloneTurn
/-!
Below a table whose final first-row tree is still active, a whole
initial part of its approximant can be used twice.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

theorem Slot.of_off (ha : a ≤ p) (hp : p ≤ P.n) (hq : a ≤ Q.n)
    (len : P.n+a = Q.n+p) (old : P.take a = Q.take a)
    (eq : ∀ i, a < i → i ≤ Q.n → ∀ r, 0 < r →
      P.p (i+(p-a)) r = move (a+1) (p-a) (Q.p i r)) :
    Slot P Q a h p a := by
  refine ⟨ha,Nat.le_refl _,hp,hq,by omega,fun x => common_initial old x.le _,?_⟩
  intro u hu hv r hr
  have he := eq (a+u) (by omega) hv _ hr
  rw [show a+u+(p-a)=p+u by omega] at he
  rw [he]
  by_cases c : Q.p (a+u) r < a+1
  · rw [move_lt c]
    apply Link.fixed
    by_cases high : r ≤ h
    · exact .of_le (by omega) high
    rw [Q.above (by omega : h < r)]
    exact .zero _ _ _
  rw [move_ge (by omega : a+1 ≤ Q.p (a+u) r)]
  exact .inr ⟨Q.p (a+u) r-a,by omega,by omega,by omega⟩

theorem Live.double_sibling (hl : P.Live) (ht : P.top = 1) (ha : P.root = a+1) (k : Nat) :
    Slot (P.expand (k+(k+1))) (P.expand k) a h (P.expand k).n a := by
  have hw := hl.root_w
  have hk : k ≤ k+(k+1) := by omega
  have hn := hl.lt
  have pre := P.expand_pre hk
  have len := hl.expand_n k
  have big := hl.expand_n (k+(k+1))
  rw [Nat.add_mul, Nat.succ_mul] at big
  have shift : (P.expand k).n-a=(k+1)*P.w := by rw [Nat.succ_mul];omega
  refine Slot.of_off (by omega) pre.le (by omega) (by omega)
    (pre.small (by omega)).symm ?_
  intro i hi hv r hr
  rw [pre.eq hv,←ha,shift]
  rcases Nat.eq_or_lt_of_le (show P.root ≤ i by omega) with e|e
  · subst i
    rw [hl.expand_head (by omega : k+1 ≤ k+(k+1)) (by omega : P.top ≤ r),
      expand_old hl.lt,move_lt (P.lt hl.pos _)]
  have u := hl.period (by omega : 0 ≤ k+1) (by omega : 0 < i-P.root)
    (by omega : P.root+(k+1)*P.w+(i-P.root) ≤ (P.expand (k+(k+1))).n) r
  rw [Nat.zero_mul,Nat.add_zero P.root,Nat.add_sub_cancel_left,Nat.add_sub_of_le (Nat.le_of_lt e),
    show P.root+(k+1)*P.w+(i-P.root)=i+(k+1)*P.w by omega] at u
  exact u

theorem Live.longer (hl : P.Live) (hk : 0 < k) : P.n ≤ (P.expand k).n := by
  rw [hl.expand_n]
  have := Nat.mul_pos hk hl.wpos
  omega

theorem Slot.unique (z : Slot P Q a h p a) (w : Slot U Q a h p a)
    (eq : P.take p = U.take p) : P = U := z.back.unique w.back eq (fun _ _ => rfl)

theorem front_self (P : Table h) (a : Nat) : (P.insert Q a).take P.n = P :=
  (P.insert_pre Q a).take_eq

variable [R : Rank h]

theorem Twig.twice (tree : Twig P a) (mp : P.Marked) (hl : P.Live)
    (extra : a+1 < P.n ∨ 1 < P.top) (hk : 0 < k) :
    let T := P.expand k
    T.insert T a ≺ʳ P := by
  have nt := tree.pos
  have big := hl.longer hk
  have bound : a < (P.expand k).n := by omega
  have ins := insert_slot ((P.expand k).take_pre a) (Nat.le_of_lt bound)
  dsimp only
  by_cases use : P.Usable a
  · have act := tree.next mp hl use (Nat.lt_succ_self k)
    have rep := duplicate (mp.expand _) bound (hl.grow (Nat.lt_succ_self k)) act
    have pre := P.expand_pre (Nat.le_succ k)
    have low := ins.prefix rep.toSlot pre (by
      have eq := rep.equal
      rw [pre.take_eq] at eq ⊢
      exact (front_self _ _).trans eq.symm)
    exact low.desc.weak.thenBelow
      (rep.rank.1.thenBelow (expand_below hl.npos _))
  unfold Usable at use
  have ht : P.top = 1 := by have hp : 0 < P.top := hl;omega
  have hr : P.root = a+1 := by
    have e := (tree.path.next (by omega)).le
    rw [hl.root_eq,ht]
    rw [hl.root_eq,ht] at use
    omega
  have sg := hl.double_sibling ht hr k
  rw [ins.unique sg (by rw [front_self,(P.expand_pre (by omega : k ≤ k+(k+1))).take_eq])]
  exact expand_below hl.npos _

end BM.Table
