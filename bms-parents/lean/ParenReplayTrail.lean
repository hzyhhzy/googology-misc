import ParenApproach
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Approach

theorem front (w : Approach X Z a s g) :
    Emb X.drop Z g := by
  have lt : X.drop.n<X.n := by rw [drop_n];have := w.before;omega
  refine ⟨w.old w.pos,Nat.le_trans (Nat.le_of_lt (w.mono lt (Nat.le_refl _))) w.bound,
    fun h h' => w.mono h (Nat.le_trans h' (Nat.le_of_lt lt)),?_⟩
  intro i hi r hr
  have l := Nat.lt_of_le_of_lt hi lt
  rw [X.drop_p l];exact w.path (Nat.le_of_lt l) hr (by omega)

theorem project [R : Rank h] (w : Approach X Z a s g)
    (mz : Z.Marked) (top : X.top=s) (root : X.root=a) (touch : Chain Z s (g a) a)
    (edge : Chain Z s (g X.n) a) : X ≼ʳ Z := by
  let B := Z.take (g X.n)
  have n : B.n=g X.n := Nat.min_eq_left w.bound
  have e : Image X B a (s+1) g := by
    refine ⟨w.pos,Nat.le_of_lt w.before,n.symm,fun _ _ h h' => w.mono h h',
      fun _ h => w.old h,?_,?_⟩
    · intro r hr
      have e : Chain Z r (g a) a := by
        rcases Nat.eq_or_lt_of_le (by omega : r≤s) with rfl|h
        · exact touch
        exact w.touch h
      exact e.cut (Z.take_pre _) (by rw [n];exact Nat.le_of_lt (w.mono w.before (Nat.le_refl _)))
    intro i r hi hr
    have l : g i≤B.n := by
      rw [n];rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact Nat.le_refl _
      exact Nat.le_of_lt (w.mono lt (Nat.le_refl _))
    by_cases lo : i=X.n → r<s
    · exact .inl ((w.path hi hr lo).cut (Z.take_pre _) l)
    have ix : i=X.n := by omega
    subst i
    rcases Nat.eq_or_lt_of_le (by omega : s≤r) with e|e
    · subst r
      right
      have live : X.Live := by unfold Live;omega
      refine ⟨rfl,top.symm,by omega,?_,edge.cut (Z.take_pre _) l⟩
      rw [←top,←live.root_eq,root]
    left;rw [top_zero (by omega : X.top<r),w.old w.pos];exact .zero _ _ _
  exact (e.rank (mz.take _)).trans (Z.desc_take _).weak
end Approach

end BM.Table
