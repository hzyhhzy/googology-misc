import ParenDecision
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- Fold an unused copy of a block back onto the original.
Only low rows can point directly to the first address. -/
structure Fold (P : Table h) (a m q p : Nat) (f : Nat → Nat) : Prop where
  left : a≤q
  right : q≤p
  bound : p≤P.n
  start : ∀ ⦃i⦄, q<i → i≤p → a≤f i
  stop : ∀ ⦃i⦄, q<i → i≤p → f i≤q
  mono : ∀ ⦃i j⦄, q<i → i<j → j≤p → f i<f j
  edge : ∀ ⦃i r⦄, q<i → i≤p → 0<r →
    (Safe a (m-1) r (P.p i r) ∧ Chain P r (f i) (P.p i r)) ∨
    (q<P.p i r ∧ Chain P r (f i) (f (P.p i r)))

namespace Fold

theorem transport (w : Fold P a m q p f) (e : Emb P Q g)
    (shift : ∀ ⦃i⦄, q<i → i≤p → g i=q+d+(i-q))
    (fixed : g q≤q+d) (endAt : p+d≤Q.n)
    (ex : ∀ ⦃i r⦄, q<i → i≤p → 0<r → Q.p (g i) r=g (P.p i r)) :
    ∃ F, Fold Q (g a) m (q+d) (p+d) F := by
  let F := fun i => g (f (i-d))
  have L := w.left
  have R := w.right
  have H := w.bound
  have sh : ∀ ⦃i⦄, q<i → i≤p → g i=i+d := by
    intro i hi hp;rw [shift hi hp];omega
  refine ⟨F,Nat.le_trans (e.weak L (by omega)) fixed,by omega,endAt,?_,?_,?_,?_⟩
  · intro i h h'
    exact e.weak (w.start (by omega) (by omega)) (Nat.le_trans (w.stop (by omega) (by omega)) (by omega))
  · intro i h h'
    exact Nat.le_trans (e.weak (w.stop (by omega) (by omega)) (by omega)) fixed
  · intro i j h h' h''
    exact e.mono (w.mono (by omega) (by omega) (by omega))
      (Nat.le_trans (w.stop (by omega) (by omega)) (by omega))
  intro i r h h' hr
  let x := i-d
  have hx : q<x := by unfold x;omega
  have hp : x≤p := by unfold x;omega
  have fx : f x≤P.n := Nat.le_trans (w.stop hx hp) (by omega)
  have y : g x=i := by rw [sh hx hp];unfold x;omega
  have b := ex hx hp hr
  rw [y] at b
  rw [b]
  rcases w.edge hx hp hr with ⟨c,z⟩|⟨c,z⟩
  · left;refine ⟨?_,e.path fx z⟩
    rcases c with l|⟨eq,o⟩
    · exact .inl (e.mono l (by omega))
    rw [eq];exact .inr ⟨rfl,o.imp_left (fun v => by rw [←eq,v,e.zero])⟩
  have v := sh c (Nat.le_trans (P.le _ _) hp)
  right;refine ⟨by omega,?_⟩
  unfold F;rw [v,Nat.add_sub_cancel]
  exact e.path fx z

theorem slide (w : Fold P a m q p f) (b : Slide P Q u d s) (uq : u≤q) :
    ∃ F, Fold Q (move u d a) m (q+d) (p+d) F := by
  apply w.transport b.emb _ (move_high _ _ _) (by rw [b.len];have := w.bound;omega)
  · intro i r h h' hr
    rw [move_ge (by omega : u≤i),b.copy (by omega : u<i) (Nat.le_trans h' w.bound)]
  intro i h _;rw [move_ge (by omega : u≤i)];omega
end Fold

end BM.Table
