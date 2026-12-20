import BMSplice
/-!
A turn rooted in the shared suffix preserves one occurrence of the edit.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z : Nat} {P Q U V : Table h}

theorem Link.inner_move (e : Link a s p q r x y) (ha : a ≤ p) (hb : a ≤ q) (ht : 0 < t)
    (w : Nat) : Link a s p q r (move (p+t) w x) (move (q+t) w y) := by
  rcases e with ⟨rfl,e⟩|⟨u,hu,rfl,rfl⟩
  · have := e.le
    rw [move_lt (by omega : x < p+t),move_lt (by omega : x < q+t)]
    exact .fixed e
  by_cases uv : u < t
  · rw [move_lt (by omega : p+u < p+t),move_lt (by omega : q+u < q+t)]
    exact .inner hu
  rw [move_ge (by omega : p+t ≤ p+u),move_ge (by omega : q+t ≤ q+u)]
  exact .inr ⟨u+w,by omega,by omega,by omega⟩

theorem Link.outer_move (e : Link a s p q r x y) (ha : a ≤ p) (hb : a ≤ q) (ht : t ≤ a) (ht' : 0 < t)
    (w : Nat) :
    Link (a+w) s (p+w) (q+w) r (move t w x) (move t w y) := by
  rcases e with ⟨rfl,e⟩|⟨u,hu,rfl,rfl⟩
  · apply Link.fixed
    unfold Safe at e ⊢
    unfold move
    split <;> omega
  rw [move_ge (by omega : t ≤ p+u),move_ge (by omega : t ≤ q+u)]
  exact .inr ⟨u,hu,by omega,by omega⟩

namespace Slot

theorem inner_roots (d : Slot P Q a s p q) (h : q < Q.n)
    (hl : Q.Live) (hu : q < Q.root) :
    ∃ t, 0 < t ∧ P.root = p+t ∧ Q.root = q+t ∧ P.w = Q.w := by
  have := d.right
  have := d.size
  rcases d.roots h hl with ⟨e,sa⟩|⟨t,ht,hp,hq⟩
  · have := sa.le; omega
  exact ⟨t,ht,hp,hq,by unfold w;omega⟩

theorem inner_turn (d : Slot P Q a s p q) (h : q < Q.n)
    (hl : Q.Live) (hu : q < Q.root) : Slot P.turn Q.turn a s p q := by
  obtain ⟨t,ht,hp,hq,hw⟩ := d.inner_roots h hl hu
  have hpl := d.live h hl
  have := d.size
  have := d.left
  have := d.right
  refine ⟨d.left,d.right,by rw [turn_n];omega,by rw [turn_n];omega,
    by rw [turn_n,turn_n];omega,?_,?_⟩
  · intro x r he
    have := he.le
    rw [turn_old (by omega : x < P.n),turn_old (by omega : x < Q.n),d.fixed he]
  intro u hu' hv r hr
  rw [turn_n] at hv
  rcases Nat.lt_trichotomy (q+u) Q.n with lt|eq|gt
  · rw [turn_old (by omega : p+u < P.n),turn_old lt]
    exact d.tail hu' (by omega) r hr
  · rw [show p+u=P.n by omega,eq,hpl.turn_seam,hl.turn_seam,seam,seam,d.top h]
    by_cases e : r < Q.top
    · rw [if_pos e,if_pos e]
      exact d.last h hr
    rw [if_neg e,if_neg e,hp,hq]
    exact d.tail ht (by have := hl.lt;omega) _ hr
  have hw' := hl.root_w
  let v := u-Q.w
  have v1 : t < v := by unfold v;omega
  have v2 : q+v ≤ Q.n := by unfold v;omega
  have f := d.tail (by omega : 0 < v) v2 r hr
  rw [show p+u=p+v+P.w by unfold v;omega,show q+u=q+v+Q.w by unfold v;omega,
    hpl.turn_copy (by omega : P.root < p+v) (by omega),
    hl.turn_copy (by omega : Q.root < q+v) v2,hp,hq,hw]
  exact f.inner_move d.left d.right ht _

end Slot
end BM.Table
