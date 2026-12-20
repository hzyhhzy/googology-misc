import BMCloneHigh
namespace BM
set_option autoImplicit false
variable {a u d : Nat}

theorem move_insert (ha : a ≤ u) (x d : Nat) :
    move (u+1) d (move a 1 x) = move a 1 (move u d x) := by
  unfold move
  repeat' first | split | omega

namespace Table
variable {h i j k b p q v x y t r s m : Nat} {P Q U V : Table h}

namespace Clone

theorem turn (c : Clone P Q a t) (hl : P.Live) (hr : a < P.root) :
    Clone P.turn Q.turn a t := by
  have hp := hl.lt
  have ha : a < P.n := by omega
  have hq := c.rebase.live hl (c.rebase.last ha)
  have ht := c.rebase.top_eq ha
  have root := (c.rebase.root_eq ha hl).symm
  rw [move_ge (Nat.le_of_lt hr)] at root
  have hw : Q.w = P.w := by
    have := hl.root_w
    have := hq.root_w
    have := c.len
    omega
  have hlen := c.len
  refine ⟨c.pos,by rw [turn_n];omega,by rw [turn_n,turn_n];omega,?_,?_,?_⟩
  · intro i hi r
    rw [turn_old (by omega : i < Q.n),turn_old (by omega : i < P.n),c.old hi]
  · intro r h
    rw [turn_old (by omega : a+1 < Q.n),turn_old ha,c.tip _ h]
  intro i hi hv r h
  rw [turn_n] at hv
  rcases Nat.lt_trichotomy i P.n with lt|e|gt
  · rw [turn_old (by omega : i+1 < Q.n),turn_old lt,c.copy hi (by omega) _ h]
  · subst i
    rw [←hlen,hq.turn_seam,hl.turn_seam,seam,seam,ht,hlen,root,
      c.copy ha (Nat.le_refl _) _ h,c.copy hr (Nat.le_of_lt hp) _ h]
    split <;> rfl
  let x := i-P.w
  have := hl.root_w
  have hx : P.root < x := by unfold x;omega
  have hx' : x ≤ P.n := by unfold x;omega
  rw [show i+1=x+1+Q.w by unfold x;omega,show i=x+P.w by unfold x;omega,
    hq.turn_copy (by omega : Q.root < x+1) (by omega),hl.turn_copy hx hx',
    c.copy (by omega : a < x) hx' _ h,root,hw,move_insert (Nat.le_of_lt hr)]

theorem pump (c : Clone P Q a t) (hl : P.Live) (hr : a < P.root) (k : Nat) :
    Clone (P.pump k) (Q.pump k) a t := by
  induction k with
  | zero => exact c
  | succ k ih =>
    exact ih.turn (hl.pump _) (by rw [hl.pump_root];omega)

theorem expand (c : Clone P Q a t) (hl : P.Live) (hr : a < P.root) (k : Nat) :
    Clone (P.expand k) (Q.expand k) a t := by
  have hp := hl.lt
  have ha : a < P.n := by omega
  have hq := c.rebase.live hl (c.rebase.last ha)
  have d := c.pump hl hr k
  have hk := hl.pump_n k
  have len := d.len
  rw [hl.expand,hq.expand,drop,drop,show (Q.pump k).n-1=(P.pump k).n-1+1 by omega]
  exact d.cut (by omega) (by omega)

end Clone
end Table
end BM
