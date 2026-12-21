import ParenFrameRank
/-!
Transitive data for contractions. The embedding from the
shorter table fixes the background and maps last to last.
The other direction is valid in any common larger background.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}
variable [R : Rank h]

structure Tucked (X Y : Table h) (a : Nat) : Prop where
  mx : X.Marked
  my : Y.Marked
  after : a<Y.n
  old : X.take a=Y.take a
  emb : ∃ f, Emb Y X f ∧ (∀ i, i≤a → f i=i) ∧ f Y.n=X.n
  upper : ∀ ⦃U V : Table h⦄ ⦃k : Nat⦄ ⦃f : Nat → Nat⦄, Chart X U a k f → Chart Y V a k f →
    U.take (a+k)=V.take (a+k) → U.Marked → V.Marked → U ≼ʳ V

theorem Clamp.tucked (w : Clamp X Y G a d) : Tucked X Y a := by
  refine ⟨w.mx,w.my,w.lty,w.xy,
    ⟨_,w.view.emb,fun i hi => move_lt (Nat.lt_of_le_of_lt hi w.bound) _,
      by rw [move_ge w.left,w.len]⟩,?_⟩
  intro U V k f x y bg mu mv
  obtain ⟨B,g,s⟩ := y.freshWith w.yg (Nat.le_of_lt w.ltg)
  have mb := g.marked w.mg (by rw [←s];exact mv.take _)
  exact (show Reframed X Y G U V B a d k f from ⟨w,x,y,g,bg,s,mu,mv,mb⟩).rank

namespace Tucked
theorem refl (mp : P.Marked) (ha : a<P.n) : Tucked P P a := by
  refine ⟨mp,mp,ha,rfl,⟨id,.id _,fun _ _ => rfl,rfl⟩,?_⟩
  intro U V k f x y bg _ _
  rw [x.unique y.toRebase bg (fun _ _ => rfl)];exact .refl _

theorem trans (w : Tucked X Y a) (z : Tucked Y Z a) : Tucked X Z a := by
  obtain ⟨f,p,h,e⟩ := w.emb
  obtain ⟨g,q,k,m⟩ := z.emb
  refine ⟨w.mx,z.my,z.after,w.old.trans z.old,
    ⟨_,q.comp p,fun i hi => by rw [Function.comp_apply,k i hi,h i hi],
      by rw [Function.comp_apply,m,e]⟩,?_⟩
  intro U V l F x y bg mu mv
  obtain ⟨B,b,s⟩ := x.freshWith w.old (Nat.le_of_lt w.after)
  have mb := b.marked w.my (by rw [←s];exact mu.take _)
  exact (w.upper x b s mu mb).trans (z.upper b y (s.symm.trans bg) mb mv)

theorem short (w : Tucked X Y a) : Y.n ≤ X.n := by
  obtain ⟨_,p,_,_⟩ := w.emb
  exact Nat.le_trans (p.tall (Nat.le_refl _)) p.bound

theorem compare (w : Tucked X Y a) (x : Rebase X U a b f) (y : Rebase Y V a b g)
    (bg : U.take b=V.take b) (same : ∀ i, i≤a → f i=g i)
    (mu : U.Marked) (mv : V.Marked) : U ≈ʳ V := by
  have ab := x.le
  constructor
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ab
    have eq : retarget a (a+k) g=retarget a (a+k) f := by
      funext i;unfold retarget;split
      · exact (same _ (by assumption)).symm
      rfl
    have q := y.chart
    rw [eq] at q
    exact w.upper x.chart q bg mu mv
  obtain ⟨F,h,fix,_⟩ := w.emb
  refine Emb.rank (f := combo a b id (f ∘ F)) ?_ mu
  apply y.restore (g := f ∘ F) (by rw [←bg];exact U.take_pre _) (h.comp x.toEmb)
  · intro i hi;rw [Function.comp_apply,fix i hi,same i hi]
  intro ht
  have l : a+1 ≤ F (a+1) := h.tall ht
  rw [Function.comp_apply,x.place (by omega : a<F (a+1)) (h.size ht)];omega

theorem rank (w : Tucked X Y a) : X ≈ʳ Y :=
  w.compare (.id _ (Nat.le_trans (Nat.le_of_lt w.after) w.short)) (.id _ (Nat.le_of_lt w.after))
    w.old (fun _ _ => rfl) w.mx w.my

end Tucked
end BM.Table
