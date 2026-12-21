import ParenCabin
/-!
A prefix ending just before a copied pivot. Each low parent
of the new last column can be read at the controlling column
of R. One actual expansion then supplies the whole next term.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Emb.addTip (hc : 0<c) (cy : c≤Y.n)
    (e : Emb (Y.take (c-1)) X f) (lt : f (c-1)<b) (bn : b≤X.n)
    (last : ∀ r, 0<r → Chain X r b (f (Y.p c r))) :
    Emb (Y.take c) X (fun x => if x=c then b else f x) := by
  have n : (Y.take (c-1)).n=c-1 := Nat.min_eq_left (by omega)
  have w : (Y.take c).n=c := Nat.min_eq_left cy
  refine ⟨by simp only [if_neg (by omega : ¬0=c),e.zero],by simpa only [w,if_true] using bn,?_,?_⟩
  · intro i j ij jn
    rw [if_neg (by omega : ¬i=c)]
    split
    · exact Nat.lt_of_le_of_lt (e.weak (by omega) (by omega : c-1≤_)) lt
    exact e.mono ij (by omega)
  intro i hi r hr
  rw [Y.take_p (by omega : i≤c)]
  by_cases a : i=c
  · subst i
    rw [if_pos rfl,if_neg (Nat.ne_of_lt (Y.lt hc _))]
    exact last _ hr
  have := Y.le i r
  rw [if_neg a,if_neg (by omega : ¬Y.p i r=c),←Y.take_p (by omega : i≤c-1)]
  exact e.hit (by omega) _

structure Runway (Y Z : Table h) (a c m : Nat) (f : Nat → Nat) : Prop where
  ac : a≤c
  cy : c≤Y.n
  emb : Emb (Y.take (c-1)) Z.drop f
  old : ∀ i, i<a → f i=i
  low : ∀ r, 0<r → r<m → Z.p Z.n r=f (Y.p c r)

namespace Cabin
theorem liftTip (w : Cabin P Q X a b m) (pre : Pre X Z) (lt : X.n<Z.n)
    (hl : Z.Live) (root : Z.root=b) (top : Z.top=m)
    (y : Slide P Y a d m) (v : Runway Y Z a (a+d) m f) :
    Emb (Y.take (a+d)) (Z.expand 1)
      (fun i => if i=a+d then Q.n+1+Z.w else f i) := by
  have c := w.bh
  have a0 := w.ab
  have aa := y.pos
  have q := w.pre.le
  have l := w.slide.len
  have u := w.slide.le
  have r := hl.root_w
  have n : (Y.take (a+d-1)).n=a+d-1 := Nat.min_eq_left (by have := v.cy;omega)
  refine Emb.addTip (by omega) v.cy (v.emb.extend (by
    have g := Z.expand_pre (by omega : 0≤1);rw [expand_zero] at g;exact g)) ?_ ?_ ?_
  · have g := v.emb.bound
    rw [drop_n,n] at g;omega
  · rw [hl.expand_n,Nat.one_mul];omega
  intro i hi
  have eq := hl.expand_copy (by omega : Z.root<Q.n+1) (by omega) (Nat.le_refl 1) i
  rw [Nat.one_mul,←pre.eq (by omega : Q.n+1≤X.n)] at eq
  apply Chain.step
  rw [eq]
  by_cases lo : i<m
  · rw [w.pivot hi lo,←root,move_self,r]
    apply Chain.step
    rw [hl.expand_seam (by omega),seam,if_pos (by omega : i<Z.top),v.low i hi lo]
    exact .refl _
  have t := w.slide.high (by omega : m≤i)
  rw [Nat.add_sub_of_le (by omega : a≤Q.n+1)] at t
  rw [t,move_lt (by have := P.lt aa i;omega : P.p a i<Z.root),
    y.high (by omega : m≤i),v.old _ (P.lt aa _)]
  exact .refl _

theorem launch [R : Rank h] (w : Cabin P Q X a b m)
    (pre : Pre X Z) (lt : X.n<Z.n) (mz : Z.Marked)
    (hl : Z.Live) (root : Z.root=b) (top : Z.top=m)
    (y : Slide P Y a d m) (v : Runway Y Z a (a+d) m f) : Y ≺ʳ Z := by
  have c := w.bh
  have a0 := w.ab
  have aa := y.pos
  have q := w.pre.le
  have up := w.slide.emb.extend pre
  have up' : Emb P (Z.expand 1) (move Z.root Z.w ∘ move a (Q.n+1-a)) := by
    rw [hl.expand]
    apply (up.comp (hl.slide mz).emb).cut (Z.turn.take_pre (Z.turn.n-1))
    rw [take_n,turn_n,Function.comp_apply]
    have g := move_high Z.root Z.w (move a (Q.n+1-a) P.n)
    have := up.bound
    rw [move_ge w.slide.le] at g ⊢
    have := w.slide.len
    omega
  have t := w.liftTip pre lt hl root top y v
  refine Weak.thenBelow (Emb.rank (y.rebase.combine t up' ?_ ?_) (mz.expand 1)) (expand_below hl.npos 1)
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|l
    · rw [move_self,if_pos rfl,Function.comp_apply,move_self,
        Nat.add_sub_of_le (by omega : i≤Q.n+1),move_ge (by omega : Z.root≤Q.n+1)]
    rw [move_lt l,if_neg (by omega : ¬i=a+d),v.old _ l,Function.comp_apply,
      move_lt l,move_lt (by omega : i<Z.root)]
  intro _;rw [if_pos rfl,Function.comp_apply,move_ge (by omega : a≤a+1),
    move_ge (by omega : Z.root≤a+1+(Q.n+1-a))];omega

end Cabin
end BM.Table
