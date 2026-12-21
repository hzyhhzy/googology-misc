import ParenTucked
/-!
Total executable relative contraction. Only the index of
the new last column is required. The rest is a prefix of the
input. The theorem simultaneously covers every permitted
retargeting, including the identity.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

def compact (P : Table h) (n t m : Nat) : Nat :=
  let G := P.recall n t m
  if _h : P.capAt P.n m t≠G ∧ P.rewind G<P.n then
    (P.take (P.rewind G)).compact n t m
  else P.n
termination_by P.n
decreasing_by rw [take_n];exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) _h.2

theorem Bloom.extend (w : Bloom (P.take i) n t m x) (f : Fair P n t m) :
    Bloom P n t m x := by
  have h := w.up
  rw [take_n] at h
  refine ⟨⟨f,w.high,w.height,w.lo,by omega,w.path.pre (P.take_pre _) w.up,?_⟩,?_⟩
  · intro s hs;rw [←P.take_p (by omega : x≤i),w.tie _ hs,
      P.take_p (by have := w.lt;omega : t≤i)]
  rw [←P.take_p (by omega : x≤i)]
  exact w.near.pre (P.take_pre _) (Nat.le_trans ((P.take i).le _ _) w.up)

variable [R : Rank h]

structure Contracted (P : Table h) (n t m u j : Nat) : Prop where
  point : Bloom P n t m j
  fair : Fair (P.capAt j m t) n t m
  short : Tucked ((P.capAt P.n m t).repin n t u) ((P.capAt j m t).repin n t u) (n-1)

theorem Bloom.contract (w : Bloom P n t m P.n) (q : Target P n t m u) :
    Contracted P n t m u (P.compact n t m) := by
  induction hn : P.n using Nat.strongRecOn generalizing P with
  | ind j ih =>
    have z := w.recall
    rw [compact]
    split
    · rename_i act
      have d := z.reel act.1
      have ci := d.bloom.crown
      have f := ih _ (by rw [←hn];exact d.beforeI) d.bloom.slice
        (q.pre (P.take_pre _) (by rw [ci.nt];exact d.ni)) ci.nt
      have l := f.point.up
      rw [ci.nt] at l
      have h := f.fair
      have a := f.short
      rw [d.bloom.sliced_cap] at a
      unfold capAt at a h
      rw [take_take,Nat.min_eq_right l] at a h
      exact ⟨f.point.extend w.toFair,h,(d.clamp q).tucked.trans a⟩
    rename_i e
    have eq : P.capAt P.n m t=P.recall n t m := by
      apply Decidable.byContradiction
      intro ne
      exact e ⟨ne,(z.reel ne).beforeI⟩
    refine ⟨w,by rw [eq];exact z.log.fair,Tucked.refl (w.aimed q).mark ?_⟩
    rw [repin_n,w.crown.n];have := w.before;have := w.lo;omega

theorem Bloom.contract_self (w : Bloom P n t m P.n) :
    Contracted P n t m t (P.compact n t m) :=
  w.contract ⟨w.toBand,w.before,.refl _⟩

theorem Contracted.local_rank (w : Contracted P n t m t j) :
    Tucked (P.capAt P.n m t) (P.capAt j m t) (n-1) := by
  have s := w.short
  rwa [repin_self,repin_self] at s

end BM.Table
