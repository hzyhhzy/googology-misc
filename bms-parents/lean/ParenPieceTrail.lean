import ParenTrail
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Piece
variable [R : Rank h]

theorem returningTrail (w : Piece P m t u i j d y z s) (eq : s=m) :
    ∃ g, Trail (P.chosen m t u d z s) P u i (P.n-1) d j s g := by
  obtain ⟨F,e,fix,last⟩ := w.short.emb
  have zy := (w.rise eq).1
  subst z;subst s
  let X := P.segmentCap u i j d y m
  let a := P.offset u i d
  let g := fun x => if x<d+a then x else F x-a
  have h := w.arm.gt
  have n : X.n=y+a := w.trimmed.n
  have b : (P.mounted m u i d j).n=j+a := w.full.n
  have hi : ∀ ⦃x⦄, d+a≤x → g x=F x-a := fun _ h => if_neg (by omega)
  have lo : ∀ ⦃x⦄, x<d+a → g x=x := fun _ h => if_pos h
  have l : ∀ ⦃x⦄, d+a≤x → x≤X.n → d≤g x := by
    intro x hx hu
    rw [hi hx];have := e.tall hu;omega
  have fs : ∀ ⦃x⦄, d+a≤x → x≤X.n → F x=g x+a := by
    intro x hx hu;rw [hi hx];have := e.tall hu;omega
  have dx : d+a≤X.n := w.trimmed.start
  have le : g X.n=j := by rw [hi dx,last,b];omega
  have st : ∀ ⦃x v⦄, d+a≤x → x<v → v≤X.n → g x<g v := by
    intro x v hx hv hu
    have := e.mono hv hu
    rw [fs hx (by omega),fs (by omega : d+a≤v) hu] at this;omega
  apply w.kin.trail (g:=g)
  change Trail X P i i (d+a-1) d j m g
  refine ⟨by omega,fun _ h => lo (by omega),lo (by omega),fun _ h h' => l (by omega) h',le,
    fun _ _ h h' hu => st (by omega) h' hu,?_⟩
  intro x r hx hu hr low
  have dx' : d+a≤x := by omega
  have sm : g x≤j ∧ (g x=j → r<m) := by
    rcases Nat.eq_or_lt_of_le hu with rfl|lt
    · exact ⟨by omega,fun _ => low rfl⟩
    have := st dx' lt (Nat.le_refl _);omega
  have path := e.edge hu r hr
  rw [fs dx' hu] at path
  change Chain _ r (g x+a) (F (X.p x r)) at path
  by_cases old : X.p x r<d+a
  · have v : X.p x r≤i := (w.localBand.outer dx' hu hr old).le
    rw [lo old]
    apply w.toLeg.pull (l dx' hu) sm.1 hr sm.2 (.inl v)
    rw [squash,if_pos (by omega : X.p x r<d),Nat.min_eq_left v]
    rw [fix _ (by omega : X.p x r≤d+a-1)] at path
    exact path
  have v := Nat.le_trans (X.le x r) hu
  have a0 := l (Nat.le_of_not_gt old) v
  apply w.toLeg.pull (l dx' hu) sm.1 hr sm.2 (.inr a0)
  rw [squash_hi _ _ a0]
  rw [fs (Nat.le_of_not_gt old) v] at path
  exact path

theorem escapingTrail (w : Piece P m t u i j d y z s) :
    ∃ g, Trail (P.chosen m t u d z s) P u i (P.n-1) d z s g := by
  let a := P.offset u i d
  let X := P.segmentCap u i j d z s
  let g := fun x => if x<d+a then x else x-a
  have e := w.trimmed
  have n : X.n=z+a := e.n
  have b := w.arm.gt
  have dz := w.dz
  have ge : ∀ ⦃x⦄, d+a≤x → g x=x-a := fun _ h => if_neg (by omega)
  have lo : ∀ ⦃x⦄, x<d+a → g x=x := fun _ h => if_pos h
  apply w.kin.trail (g:=g)
  change Trail X P i i (d+a-1) d z s g
  refine ⟨by omega,fun _ h => lo (by omega),lo (by omega),?_,by rw [ge (by omega : d+a≤X.n)];omega,
    ?_,?_⟩
  · intro x hx _;rw [ge (by omega : d+a≤x)];omega
  · intro x y hx hy _;rw [ge (by omega : d+a≤x),ge (by omega : d+a≤y)];omega
  intro v r hv hu hr hl
  obtain ⟨x,dx,xz,rfl⟩ : ∃ x, d≤x ∧ x≤z ∧ v=x+a := ⟨v-a,by omega,by omega,by omega⟩
  have l : x=z → r<s := by omega
  rw [ge (by omega : d+a≤x+a),Nat.add_sub_cancel]
  have c : X.p (x+a) r=squash i d a (P.p x r) := e.read dx xz hr l
  rw [c]
  rcases w.safe dx (Nat.le_trans xz w.zn) hr with h|h|h
  · rw [squash_lt b h,lo (by omega : P.p x r<d+a)];exact .one _ _ _
  · rw [h,squash_mid (Nat.le_refl _) b,lo (by omega : i<d+a),←h];exact .one _ _ _
  rw [squash_hi _ _ h,ge (by omega : d+a≤P.p x r+a),Nat.add_sub_cancel];exact .one _ _ _

end Piece
end BM.Table
