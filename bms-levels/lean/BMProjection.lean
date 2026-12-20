import BMImageLift
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y : Table h}

namespace Deck

theorem volume (w : Deck P a v s) : P.n = (P.project a v).n+(v-a) := by
  rw [project_n];have := w.endV;omega

theorem previous (w : Deck P a v s) : Slide (P.project a v).drop P.drop a (v-a) s := by
  have len := w.volume
  have n := w.past
  have t := w.endV
  have av := Nat.add_sub_of_le w.av
  refine ⟨w.pos,by rw [drop_n];omega,by rw [drop_n,drop_n];omega,?_,?_,?_,?_⟩
  · intro i r e
    have h1 : i < (P.project a v).n := by omega
    rw [drop_p (by omega : i < P.n),drop_p h1,project_past P h1]
  · intro r hr
    rw [av,drop_p t,drop_p n,project_past P n,w.high hr]
  · intro r hr
    rw [av]
    exact (w.back hr).cut (P.take_pre _) (by rw [drop_n];omega)
  intro i hi hi' r
  rw [drop_n] at hi'
  have h1 : i < (P.project a v).n := by omega
  rw [drop_p (by omega : i+(v-a) < P.n),drop_p h1,project_past P h1,
    w.copy (by omega : v < i+(v-a)) (by omega),Nat.add_sub_cancel]

theorem cap_ctrl (w : Deck P a v s) (e : 0 < P.cutAt a v) :
    (P.project a v).top = P.cutAt a v := by
  rw [w.ctrl,point,if_neg (Nat.ne_of_gt e)]

theorem image (w : Deck P a v s) : Image (P.project a v) P a s (move a (v-a)) := by
  have n := w.past
  have len := w.volume
  have av := Nat.add_sub_of_le w.av
  refine ⟨w.pos,Nat.le_of_lt n,by rw [move_ge (Nat.le_of_lt n),←len],
    fun _ _ h _ => move_mono h,fun _ hi => move_lt hi _,?_,?_⟩
  · intro r hr
    rw [move_self,av];exact w.back hr
  intro i r hi hr
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    rw [move_ge (Nat.le_of_lt n),←len]
    by_cases high : (P.project a v).top < r
    · rw [top_zero high,move_lt w.pos]
      exact .inl (.zero _ _ _)
    by_cases cap : r = P.cutAt a v
    · subst r
      obtain ⟨_,low,_,c⟩ := w.cut hr
      exact .inr ⟨rfl,(w.cap_ctrl hr).symm,low,w.atCut hr,.step c⟩
    have h : 0 < P.cutAt a v → r < P.cutAt a v := by
      intro hp
      rw [w.cap_ctrl hp] at high;omega
    rw [w.exact hr h]
    exact .inl (.one _ _ _)
  have b := w.previous.emb.extend (P.take_pre _)
  have hit := b.hit (by rw [drop_n];omega : i ≤ (P.project a v).drop.n) r
  rw [drop_p lt] at hit
  exact .inl hit

end Deck

theorem Stage.image (w : Stage P C G d) :
    Image (P.quotient G d) P G.root G.top (move G.root (d*G.w)) := by
  rcases Nat.eq_or_lt_of_le w.left with e|e
  · rw [w.front e.symm];exact (w.head_slide e.symm).image
  have z := (w.deck e).image
  rw [Nat.add_sub_cancel_left] at z
  rw [w.body e]
  exact z

theorem Stage.slip (w : Stage P C G d) (e : G.root+d*G.w < C.n)
    (slip : P.Slips G.root (G.root+d*G.w) G.top) :
    Stage P.lower C G d ∧ P.quotient G d = P.lower.quotient G d ∧ 1 < P.top := by
  have ne : P ≠ C := fun h => w.steady e (h ▸ slip)
  have c := w.ant ne
  refine ⟨c,by rw [w.body e,c.body e];exact (w.deck e).stopped slip,?_⟩
  have z := c.deck e
  have point := (w.deck e).middle slip
  have lo : 1 < P.point G.root (G.root+d*G.w) := by
    have p := point.1
    have y := point.2.2.2.1.2
    by_cases eq : P.point G.root (G.root+d*G.w) = 1
    · rw [eq] at y;have := z.first;omega
    omega
  exact Nat.lt_of_lt_of_le lo (w.deck e).point_le

end BM.Table
