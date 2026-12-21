import ParenUpstream
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Slot.earlierBed (w : Slot P Q a h p a) (m : P.Marked) (o : (P.take a).Ordinary)
    (before : t≤a) (z : Bed P i t) : Bed Q i t := by
  have v : Provenance P Q a a :=
    ⟨fun _ l e => False.elim (by omega),fun _ _ l e => False.elim (by omega)⟩
  have j := (w.fringe m).simple rfl v z.pos z.wall before
  apply j.upstream v o z
  · intro d h _
    exact .inr ⟨.inl h,fun _ _ e l => False.elim (by omega)⟩
  · intro s u l _ _ ax lx;omega
  intro s d u v _ _ _
  exact ⟨⟨fun l => False.elim (by omega),fun _ h e => False.elim (by omega),
    fun e => False.elim (by omega)⟩,fun _ _ g l => False.elim (by omega)⟩

theorem Wall.truncate (w : Wall P i t) (l : Wall P a p) (at0 : a≤t) (tp : t≤p) :
    Wall P i p := by
  refine ⟨Nat.le_trans w.base tp,l.le,?_⟩
  intro x hx n e
  exact w.edge (by omega) n (Nat.le_trans (l.edge hx n e) at0)

theorem LocalBlock.short (v : LocalBlock P i t)
    (ia : i≤a) (at0 : a≤t) (o : (P.take a).Standard) : LocalBlock P i a := by
  have n := Nat.le_trans at0 v.le
  refine ⟨v.pos,ia,n,fun _ l r => v.line l (Nat.le_trans r at0),
    fun _ l r => v.first l (Nat.le_trans r at0),
    fun _ _ _ l r e => v.high l r (Nat.le_trans e at0),?_⟩
  intro h
  have eq : (P.take a).n=a := Nat.min_eq_left n
  have live : (P.take a).Live := by
    have pos := Nat.lt_of_lt_of_le v.pos (v.line h at0)
    unfold Live
    by_cases e : (P.take a).top<1
    · have g := top_zero e
      rw [eq,P.take_p (Nat.le_refl _)] at g;omega
    omega
  have sc := Screen.of_good (i := i) (P.take_pre a) o live
  rw [eq] at sc
  exact sc h

end BM.Table
