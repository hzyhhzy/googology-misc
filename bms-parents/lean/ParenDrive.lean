import ParenInherit
/-!
A final column pointing directly back to the skipped anchor at
all lower positive rows. Store the descent producing the intervening
front_n before any external copies are made.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {U V : Table h}

structure Drive (X P : Table h) : Prop where
  mx : X.Marked
  mp : P.Marked
  pos : P.Live
  left : P.n < X.n
  same : SameLow (X.take P.n) P (P.top-1)
  terminal : ∀ ⦃r⦄, 0 < r → r < P.top → X.p X.n r = P.n
  upper : ∀ ⦃r⦄, P.top ≤ r → X.p X.n r = P.p P.n r
  data : ∃ D E k f, D.Marked ∧ 0 < k ∧ D.top = P.top ∧ Desc (D.expand k) E ∧
    E.take D.n = D.lower ∧ Mask D P (P.top-1) f ∧ Rebase E X.drop D.n P.n f ∧
    Mask D.lower (X.take P.n) (P.top-1) f

namespace Drive
theorem front_n (w : Drive X P) : (X.take P.n).n = P.n := Nat.min_eq_left (Nat.le_of_lt w.left)

theorem old (w : Drive X P) (hi : i ≤ P.n) (hr : i = P.n → r < P.top) :
    X.p i r = P.p i r := by
  rw [←X.take_p hi]
  rcases Nat.eq_or_lt_of_le hi with he|lt
  · subst i
    have := w.same.low (show r ≤ P.top-1 by have := hr rfl;omega)
    rwa [w.front_n] at this
  exact w.same.past (by rw [w.front_n];omega) _

theorem front (w : Drive X P) : Slide P X P.n (X.n-P.n) P.top := by
  have := w.left
  refine ⟨w.pos.npos,Nat.le_refl _,by omega,?_,?_,?_,?_⟩
  · intro i r t;exact w.old (by omega) (by omega)
  · intro r hr;rw [Nat.add_sub_of_le (Nat.le_of_lt w.left),w.upper hr]
  · intro r hr
    rw [Nat.add_sub_of_le (Nat.le_of_lt w.left)]
    by_cases hz : r = 0
    · subst r;exact .base X (Nat.le_of_lt w.left)
    rw [←w.terminal (by omega : 0 < r) hr]
    exact .one _ _ _
  intro i hi hi';omega

theorem mask (w : Drive X P) : Mask P X (P.top-1) (move P.n (X.n-P.n)) := by
  refine ⟨w.front.emb,by rw [move_self,Nat.add_sub_of_le (Nat.le_of_lt w.left)],?_⟩
  intro r hr
  rw [w.upper (by omega : P.top ≤ r),move_lt (P.lt w.pos.npos _)]

theorem top (w : Drive X P) : X.top = P.top := w.mask.top (by have : 0 < P.top := w.pos;omega)
theorem root (w : Drive X P) : X.root = P.root := by
  rw [←w.mask.root (by have : 0 < P.top := w.pos;omega),move_lt w.pos.lt]
theorem active (w : Drive X P) : X.Live := w.mask.live w.pos w.mask.last

theorem slide (w : Drive X P) (lx : Slide X U u k m)
    (lp : Slide P V u k m) (safe : Safe P.n P.top m u)
    (same : ∀ ⦃i r⦄, Safe (P.n+k) (P.top-1) r i → U.p i r = V.p i r)
    (mu : U.Marked) (mv : V.Marked) : Drive U V ∧ V.top = P.top := by
  have hu := safe.le
  have h1 := w.left
  have hi : u < X.n := by omega
  have mt : Mask P V (P.top-1) (move u k ∘ id) := (Mask.id _ _).slide_row lp safe
  have top := mt.top (by have : 0 < P.top := w.pos;omega)
  have act : V.Live := mt.live w.pos mt.last
  have nv := lp.len
  have nu := lx.len
  have nv' : (U.take V.n).n = V.n := by rw [take_n];omega
  refine ⟨⟨mu,mv,act,by omega,⟨⟨nv',?_⟩,?_⟩,?_,?_,?_⟩,top⟩
  · intro i h r
    rw [nv'] at h
    rw [U.take_p (Nat.le_of_lt h),same (.inl (by omega))]
  · intro r hr
    rw [nv',U.take_p (Nat.le_refl _),same (.of_le (by omega) (by omega))]
  · intro r hr ht
    rw [nu,lx.copy hi (Nat.le_refl _),w.terminal hr (by omega),move_ge hu,nv]
  · intro r hr
    rw [nu,nv,lx.copy hi (Nat.le_refl _),w.upper (by omega),
      lp.row hu (Nat.le_refl _) (fun eq => Nat.le_trans (safe.limit lx.pos eq.symm) (by omega))]
  obtain ⟨D,E,j,f,md,hj,t,desc,old,mask,b,e⟩ := w.data
  have drop : Slide X.drop U.drop u k m := by
    have f := lx.cut (by omega : u ≤ X.n-1) (Nat.sub_le _ _)
    rw [show X.n-1+k = U.n-1 by omega] at f
    exact f
  rw [top,nv]
  exact ⟨D,E,j,_,md,hj,t,desc,old,mask.slide_row lp safe,
    b.slide drop hu,e.slide_row (lx.cut hu (Nat.le_of_lt h1)) (by rw [w.front_n];exact safe)⟩

end Drive
end BM.Table
