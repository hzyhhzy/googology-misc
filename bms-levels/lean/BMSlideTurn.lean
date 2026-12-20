import BMActive
/-! An insertion before a controller's root commutes with every turn.
At the root itself its modified rows must be below the controller. -/
namespace BM
set_option autoImplicit false

theorem move_conjugate {a u : Nat} (e : u ≤ a) (d k i : Nat) :
    move u d (move a k i) = move (a+d) k (move u d i) := by
  unfold move
  repeat' first | split | omega

theorem move_cross {a u k : Nat} (e : u ≤ a) (ha : a ≤ u+k) (d i : Nat) :
    move u (k+d) i = move a d (move u k i) := by
  unfold move
  repeat' first | split | omega

end BM

namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace Slide

theorem top (e : Slide P Q u d m) (hi : u < P.n) : Q.top = P.top := e.rebase.top_eq hi

theorem root (e : Slide P Q u d m) (l : P.Live) (hi : u < P.n) :
    Q.root = move u d P.root := (e.rebase.root_eq hi l).symm

theorem live (e : Slide P Q u d m) (l : P.Live) (hi : u < P.n) : Q.Live :=
  e.emb.live l (by rw [e.len,move_ge (Nat.le_of_lt hi)])

theorem width (e : Slide P Q u d m) (l : P.Live) (hu : u ≤ P.root) :
    Q.w = P.w := by
  have hi := Nat.lt_of_le_of_lt hu l.lt
  rw [Table.w,Table.w,e.root l hi,e.len,move_ge hu];omega

theorem turn (e : Slide P Q u d m) (l : P.Live) (hu : u ≤ P.root)
    (hm : u = P.root → m ≤ P.top) : Slide P.turn Q.turn u d m := by
  have hi := Nat.lt_of_le_of_lt hu l.lt
  have t := e.live l hi
  have root := e.root l hi
  rw [move_ge hu] at root
  have w := e.width l hu
  have len := e.len
  refine ⟨e.pos,by rw [turn_n];omega,by rw [turn_n,turn_n];omega,?_,?_,?_,?_⟩
  · intro i r h
    rw [turn_old (by omega : i < Q.n),turn_old (by omega : i < P.n),e.old h]
  · intro r hr
    rw [turn_old (by omega : u+d < Q.n),turn_old hi,e.high hr]
  · intro r hr;exact (e.low hr).turn_old (by omega)
  intro i h h' r
  rw [turn_n] at h'
  rcases Nat.lt_trichotomy i P.n with lt|eq|gt
  · rw [turn_old (by omega : i+d < Q.n),turn_old lt,e.copy h (by omega)]
  · subst i
    rw [←len,t.turn_seam,l.turn_seam,seam,seam,e.top hi,root]
    by_cases hr : r < P.top
    · rw [if_pos hr,if_pos hr,len,e.copy h (Nat.le_refl _)]
    rw [if_neg hr,if_neg hr,e.row hu (Nat.le_of_lt l.lt) (by
      intro eh;exact Nat.le_trans (hm eh.symm) (by omega : P.top ≤ r))]
  let j := i-P.w
  have := l.root_w
  have hj : P.root < j := by unfold j;omega
  have hj' : j ≤ P.n := by unfold j;omega
  rw [show i+d=j+d+Q.w by unfold j;omega,show i=j+P.w by unfold j;omega,
    t.turn_copy (by omega : Q.root < j+d) (by omega),l.turn_copy hj hj',
    e.copy (by omega : u < j) hj',root,w,move_conjugate hu]

theorem pump (e : Slide P Q u d m) (l : P.Live) (hu : u ≤ P.root)
    (hm : u = P.root → m ≤ P.top) (k : Nat) :
    Slide (P.pump k) (Q.pump k) u d m := by
  induction k with
  | zero => exact e
  | succ k ih =>
    apply ih.turn (l.pump _) (by rw [l.pump_root];omega)
    rw [l.pump_root,l.pump_top]
    exact fun _ => hm (by omega)

theorem expand (e : Slide P Q u d m) (l : P.Live) (hu : u ≤ P.root)
    (hm : u = P.root → m ≤ P.top) (k : Nat) :
    Slide (P.expand k) (Q.expand k) u d m := by
  have h := e.pump l hu hm k
  have len := h.len
  have hi := Nat.lt_of_le_of_lt hu l.lt
  have hp := l.pump_n k
  rw [l.expand,(e.live l hi).expand,drop,drop,
    show (Q.pump k).n-1=(P.pump k).n-1+d by omega]
  exact h.cut (by omega) (by omega)

end Slide
end BM.Table
