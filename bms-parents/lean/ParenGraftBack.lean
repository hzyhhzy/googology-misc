import ParenGraftPath
/-!
The relative comparison omits the old anchor at high
rows. Exactly for the remaining endpoints, a path in
the translated table lifts to a path in the source.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

namespace Graft


theorem band (w : Graft P i d j k t m s) : Band (P.graft d j k t s) (d+k) t m := by
  have dj := w.dj
  have dt := w.td
  have wi := w.width
  refine ⟨w.ordinary,w.pos,by omega,by rw [graft_n];omega,by rw [graft_n];omega,?_,?_⟩
  · intro y dy yj
    rw [graft_n] at yj
    obtain ⟨x,dx,xj,rfl⟩ : ∃ x, d≤x ∧ x≤j ∧ y=x+k := ⟨y-k,by omega,by omega,by omega⟩
    rcases Nat.eq_or_lt_of_le dx with l|l
    · subst x;rw [w.start];omega
    rw [w.cell dx xj (by omega) (by have := w.cut;omega),squash_hi _ _ (w.tree l xj)]
    have := w.tree l xj;omega
  intro y r dy yj hr sm
  rw [graft_n] at yj
  obtain ⟨x,dx,xj,rfl⟩ : ∃ x, d≤x ∧ x≤j ∧ y=x+k := ⟨y-k,by omega,by omega,by omega⟩
  by_cases lo : x=j → r≤s
  · rw [w.cell dx xj hr lo] at sm ⊢
    rcases w.free dx xj hr lo with (l|e|l)|⟨rfl,rfl,le,a,b,_⟩
    · rw [squash_lt dt l];exact .inl l
    · have := w.bound dx xj hr lo e
      rw [squash_mid (by rw [e];exact w.ti) (by rw [e];exact w.left)]
      exact Safe.of_le (Nat.le_refl _) this
    · rw [squash_hi _ _ l] at sm;omega
    rw [squash_mid a (Nat.lt_trans b w.left)]
    exact Safe.of_le (Nat.le_refl _) le
  have e : x=j := by omega
  subst x;rw [w.clear (by omega : s<r)];exact .zero _ _ _

def Watch (d t m r a : Nat) := d≤a ∨ 0<r ∧ (a<t ∨ a=t ∧ r<m)

theorem back' (w : Graft P i d j k t m s) (ok : Watch d t m r a ∨ t=i ∧ a=t)
    (db : d≤b) (bj : b≤j) (lo : b=j → r<s)
    (c : Chain (P.graft d j k t s) r (b+k) (squash t d k a)) :
    Chain P r b a := by
  have dt := w.td
  have ti := w.ti
  have id' := w.left
  have il := Nat.le_trans (Nat.le_of_lt id') (Nat.le_trans w.dj w.endAt)
  by_cases hr : r=0
  · subst r;apply Chain.base
    have := c.le;unfold squash at this;split at this <;> omega
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases ab : a=b
    · subst b;exact .refl _
    have c' := c.next (by unfold squash;split <;> omega)
    rw [w.cell db bj (by omega) (by omega)] at c'
    apply Chain.step
    have lt := P.lt (by have := w.dp;omega : 0<b) r
    rcases w.clean db bj (by omega : 0<r) lo with l|e|l
    · rw [squash_lt dt l] at c'
      have aa := c'.le
      have sm : a<t := by unfold squash at aa;split at aa <;> omega
      rw [squash_lt dt sm] at c'
      exact c'.same fun _ _ h => (w.old (by omega) _).symm
    · rw [e,squash_mid ti id'] at c'
      rw [e]
      have aa := c'.le
      have sm : a≤t := by unfold Watch at ok;unfold squash at aa;split at aa <;> omega
      rw [show squash t d k a=a by unfold squash;split <;> omega] at c'
      have z : Chain P r t a := c'.same fun _ _ h => (w.old (by omega) _).symm
      by_cases eq : t=i
      · rw [←eq];exact z
      have ok := ok.resolve_right (by omega)
      by_cases low : r<m
      · exact (w.ord.marked.mono il w.link (by omega)).trans z
      have le := w.bound db bj (by omega) (by omega) e
      have eq : r=m := by omega
      subst r
      rcases w.joint with f|f
      · exact f.trans z
      apply Chain.step
      rw [f m (by have := w.high;omega)]
      exact z.next (by unfold Watch at ok;omega)
    rw [squash_hi _ _ l] at c'
    exact ih _ lt l (by omega) (by omega) c'

theorem back (w : Graft P i d j k t m s) (ok : Watch d t m r a)
    (db : d≤b) (bj : b≤j) (lo : b=j → r<s)
    (c : Chain (P.graft d j k t s) r (b+k) (squash t d k a)) :
    Chain P r b a := w.back' (.inl ok) db bj lo c

theorem leftCell (w : Graft P i d j k t m s) (ok : Watch d t m r a)
    (ap : 0<a) (aj : a<j) (hy : 0<y) :
    (P.graft d j k t s).p (squash t d k a) y=squash t d k (P.p a y) ∧
    Clean t i d (P.p a y) := by
  rcases ok with l|⟨_,e⟩
  · rw [squash_hi _ _ l,w.cell l (by omega) hy (by omega)]
    exact ⟨rfl,w.clean l (by omega) hy (by omega)⟩
  have f := P.lt ap y
  have dt := w.td
  have g : squash t d k a=a := by unfold squash;split <;> omega
  rw [g,w.old (by omega : a<d+k),squash_lt dt (by omega : P.p a y<t)]
  exact ⟨rfl,.inl (by omega)⟩

end Graft
end BM.Table
