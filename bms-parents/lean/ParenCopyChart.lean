import ParenTailCover
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem CopyAt.chart (b : CopyAt X a r) (ua : u≤a)
    (first : u<a → r=1) :
    Chart X (X.fullCopy a r 1) (max u (a-1)) (X.n+1-a) (move a (X.n+1-a)) := by
  have l := b.le
  have p := b.pos
  rcases Nat.eq_or_lt_of_le ua with e|lt
  · subst u
    rw [Nat.max_eq_left (by omega : a-1≤a)]
    have w := b.one
    refine ⟨⟨w.emb,l,by rw [move_self];omega,by rw [w.len];omega,?_,?_⟩,fun _ h => move_ge (by omega) _⟩
    · intro i h _;rw [move_ge (by omega : a≤i)];omega
    intro i hi hn t _
    rw [move_ge (by omega : a≤i),w.copy hi hn]
  rw [Nat.max_eq_right (by omega : u≤a-1)]
  have h := b.one
  rw [first lt] at h
  have sh : Slide X (X.fullCopy a 1 1) (a-1+1) (X.n+1-a) 1 := by
    rw [Nat.sub_add_cancel p];exact h
  have q := sh.whole (Nat.le_refl _) (by omega : a-1≤X.n)
  rw [Nat.sub_add_cancel p] at q
  rw [first lt]
  exact ⟨q,fun _ y => move_ge (by omega) _⟩

theorem CopyAt.push (b : CopyAt X a r) (ua : u≤a)
    (first : u<a → r=1) (v : Chart (X.fullCopy a r 1) V X.n k f) :
    Chart X V (max u (a-1)) (X.n+1-a+k) (f ∘ move a (X.n+1-a)) := by
  have l := b.le
  have p := b.pos
  have s := b.chart ua first
  apply s.after
  have y : X.n≤max u (a-1)+(X.n+1-a) := by omega
  exact ⟨v.through y (by rw [s.len];omega),fun _ h => v.shift (by omega)⟩

theorem CopyAt.ret (b : CopyAt X a r) (ua : u≤a) (ax : a<X.n) (hi : u=a → m<r)
    (v : Chart (X.fullCopy a r 1) V X.n k f) (_hr : 0<s) (lo : Safe u m s i) :
    Chain V.drop s ((f ∘ move a (X.n+1-a)) i) (f i) := by
  have p := b.pos
  have l := b.le
  rw [Function.comp_apply]
  rcases Nat.eq_or_lt_of_le (Nat.le_trans lo.le ua) with eq|lt
  · subst i
    have h := hi (by have := lo.le;omega)
    have y := b.one.low (by unfold Safe at lo;omega : s<r)
    rw [move_self]
    apply (v.path (by rw [b.one.len];omega : a+(X.n+1-a)≤(X.fullCopy a r 1).n) y).cut (V.take_pre _)
    rw [take_n,v.len,b.one.len,v.shift (by omega : X.n<a+(X.n+1-a))]
    omega
  rw [move_lt lt];exact .refl _

end BM.Table
