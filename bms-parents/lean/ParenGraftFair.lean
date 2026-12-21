import ParenGraftWord
/-!
Return pairs and their descendant words satisfy the relative
comparison. A final cut can only weaken the right-hand word.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

namespace Graft


theorem readBack (w : Graft P i d j k t m s) (ok : Watch d t m r a)
    (ap : 0<a) (ab : a<b) (db : d≤b) (bj : b≤j) (hy : 0<y) (lo : b=j → y<s)
    (eq : (P.graft d j k t s).p (b+k) y = (P.graft d j k t s).p (squash t d k a) y) :
    P.p b y=P.p a y := by
  obtain ⟨e,cl⟩ := w.leftCell ok ap (by omega) hy
  rw [e,w.cell db bj hy (by omega)] at eq
  exact (w.clean db bj hy lo).inj cl w.ti w.left eq

theorem inorder (w : Graft P i d j k t m s) (ok : Watch d t m r a)
    (db : d≤b) (bj : b≤j) (p : (P.graft d j k t s).Pair r (squash t d k a) (b+k)) :
    (P.graft d j k t s).InOrder r (squash t d k a) (b+k) := by
  have ap : 0<a := by
    have := p.pos
    unfold squash at this;split at this <;> have := w.dp <;> omega
  have ab : a<b := by
    have := p.lt
    unfold squash at this;split at this <;> omega
  have ord : (b=j → r+1<s) → P.InOrder r a b := by
    intro lo
    exact w.good.order (Nat.zero_le _) ⟨p.row,ap,ab,Nat.le_trans bj w.endAt,
      w.back ok db bj (by omega) p.path,w.readBack ok ap ab db bj (by omega) lo p.eq.symm |>.symm⟩
  constructor
  · intro y hy prev
    rcases Nat.eq_or_lt_of_le (show r+1≤y by omega) with eq|gt
    · subst y;rw [p.eq];omega
    by_cases lo : b=j → y≤s
    · have g := ord (by omega)
      rw [w.cell db bj (by omega) lo,(w.leftCell ok ap (by omega) (by omega : 0<y)).1]
      apply squash_mono
      apply g.lead _ hy
      intro v hv hv'
      exact w.readBack ok ap ab db bj (by omega) (by omega) (prev _ hv hv')
    have e : b=j := by omega
    subst b;rw [w.clear (by omega : s<y)];omega
  intro tie
  rcases Nat.eq_or_lt_of_le bj with e|lt
  · intro u hu ub;rw [graft_n] at ub;omega
  exact w.rival ok ab db ((ord (by omega)).next fun _ hy =>
    w.readBack ok ap ab db bj (by omega) (by omega) (tie _ hy))

theorem fair (w : Graft P i d j k t m s) : Fair (P.graft d j k t s) (d+k) t m := by
  refine ⟨w.band,?_,?_⟩
  · rw [take_same _ (by rw [graft_n];have := w.dj;omega) w.frozen
      (fun _ hi => w.old (by have := w.dp;omega))]
    exact w.good.take _
  intro r a y dy ok p
  have yj := p.le
  rw [graft_n] at yj
  obtain ⟨b,db,bj,rfl⟩ : ∃ b, d≤b ∧ b≤j ∧ y=b+k := ⟨y-k,by omega,by omega,by omega⟩
  rcases ok with h|l|l
  · omega
  · have eq : squash t d k (a-k)=a := by rw [squash_hi _ _ (by omega : d≤a-k)];omega
    rw [←eq] at p ⊢
    exact w.inorder (.inl (by omega)) db bj p
  have eq : squash t d k a=a := by have := w.td;unfold squash;split <;> omega
  have p' : (P.graft d j k t s).Pair r (squash t d k a) (b+k) := by rw [eq];exact p
  have out := w.inorder (.inr l) db bj p'
  rw [eq] at out;exact out

theorem bloom (w : Graft P i d j k t m s) (mh : m≤h) (hs : h≤s)
    (near : Chain P m (P.p j (m-1)) i) (tie : P.Tie (m-1) t j) :
    Bloom (P.graft d j k t s) (d+k) t m (j+k) := by
  have hi := w.high
  have lo : 0<m-1 := by omega
  have f := w.forward (by omega : 0<m) near (P.lt (by have := w.dj;have := w.dp;omega) _)
    (w.clean w.dj (Nat.le_refl _) lo (by omega)) (.inr (.inl rfl)) (by omega)
  rw [squash_mid w.ti w.left,←w.cell w.dj (Nat.le_refl _) lo (by omega)] at f
  refine ⟨⟨w.fair,hi,mh,w.band.start,Nat.le_refl _,?_,?_⟩,f⟩
  · apply Chain.step
    exact w.ordinary.marked.mono (Nat.le_trans (le _ _ _) (Nat.le_refl _ : j+k≤j+k)) f (by omega)
  intro y hy
  by_cases h' : y≤h
  · rw [w.old (by have := w.td;omega : t<d+k),w.cell w.dj (Nat.le_refl _) (by omega) (by omega),
      tie y hy,squash_lt w.td (P.lt w.pos _)]
  rw [above _ (by omega : h<y),above _ (by omega : h<y)]

end Graft
end BM.Table
