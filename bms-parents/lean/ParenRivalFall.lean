import ParenGateCap
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Lowering the last column with an unchanged first parent
cannot turn a successful comparison at an earlier pair into failure. -/
theorem Fall.rival (d : Fall P Q) (one : Q.p Q.n 1=P.p P.n 1)
    (ab : a<b) (f : Rival P a b) : Rival Q a b := by
  by_cases eq : P=Q
  · rwa [←eq]
  obtain ⟨r,z⟩ := d.strict_diff eq
  have n := d.size
  intro t ht hn st mt s hs same
  have lo : a+t<P.n := by omega
  have stream : Stream P b t := by
    intro u hu hl
    rcases Nat.eq_or_lt_of_le (by omega : b+u≤P.n) with e|e
    · rw [e,←one,n,←e];exact st _ hu hl
    rw [←z.cols _ e];exact st _ hu hl
  have match' : Match P a b t := by
    intro u hu hl j hj
    rw [←z.cols _ (by omega : b+u<P.n),←z.cols _ (by omega : a+u<P.n)]
    exact mt _ hu hl _ hj
  have before (j : Nat) (hj : j<r) : Q.p (b+t) j=P.p (b+t) j := by
    rcases Nat.eq_or_lt_of_le (by omega : b+t≤P.n) with e|e
    · rw [e];exact z.rows _ hj
    exact z.cols _ e _
  rw [z.cols _ lo]
  by_cases early : b+t<P.n
  · rw [z.cols _ early]
    exact f t ht (by omega) stream match' s hs (by
      intro j hj h
      rw [←z.cols _ early,←z.cols _ lo];exact same _ hj h)
  have e : b+t=P.n := by omega
  have test (k : Nat) (hk : 0<k) (h1 : k≤s) (h2 : k≤r) :
      P.p (b+t) k≤move a (b-a) (P.p (a+t) k) := by
    apply f t ht (by omega) stream match' k hk
    intro j hj h
    rw [←before _ (by omega : j<r),←z.cols _ lo]
    exact same _ hj (by omega)
  rcases Nat.lt_trichotomy s r with l|l|l
  · rw [before _ l];exact test _ hs (by omega) (by omega)
  · subst s
    exact Nat.le_trans (by rw [e];exact Nat.le_of_lt z.lt) (test r hs (by omega) (by omega))
  have u := same r z.rpos l
  rw [z.cols _ lo] at u
  have v := test r z.rpos (by omega) (by omega)
  rw [←u,e] at v
  exact False.elim (Nat.not_le_of_lt z.lt v)

theorem Fall.pairBefore (d : Fall P Q) (one : Q.p Q.n 1=P.p P.n 1)
    (hb : b<P.n) (v : Pair Q r a b) (ord : Ordered P a) : InOrder Q r a b := by
  have l := v.lt
  have old (i : Nat) (hi : i≤b) (s : Nat) : Q.p i s=P.p i s :=
    d.old (by omega) _
  have p : Pair P r a b :=
    ⟨v.row,v.pos,l,Nat.le_of_lt hb,v.path.same (fun _ _ h => (old _ h _).symm),
      by rw [←old a (by omega),←old b (by omega),v.eq]⟩
  have e := ord (Nat.le_refl _) p
  constructor
  · intro s hs h
    rw [old _ (Nat.le_refl _),old _ (Nat.le_of_lt l)]
    apply e.lead s hs
    intro j hj hj'
    rw [←old _ (Nat.le_refl _),←old _ (Nat.le_of_lt l)]
    exact h _ hj hj'
  intro tie
  apply d.rival one l
  apply e.next
  intro j hj
  rw [←old _ (Nat.le_refl _),←old _ (Nat.le_of_lt l)];exact tie _ hj

end BM.Table
