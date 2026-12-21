import ParenGraftBack
/-!
Translate the relative addresses in the word of descendants.
An external left endpoint stays in the frozen prefix by
the width estimate.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

namespace Graft


theorem moved (w : Graft P i d j k t m s) (ok : Watch d t m r a)
    (ab : a<b) (db : d≤b) (bj : b+u≤j) (hy : 0<y) :
    move (squash t d k a) (b+k-squash t d k a) ((P.graft d j k t s).p (squash t d k a+u) y)
      =squash t d k (move a (b-a) (P.p (a+u) y)) ∧
    Clean t i d (move a (b-a) (P.p (a+u) y)) := by
  have td := w.td
  rcases ok with l|⟨_,l⟩
  · rw [squash_hi _ _ l,show a+k+u=a+u+k by omega,w.cell (by omega : d≤a+u)
      (by omega) hy (by omega)]
    have c := w.clean (by omega : d≤a+u) (by omega) hy (by omega)
    by_cases sm : P.p (a+u) y<a
    · rw [move_lt sm,move_lt (show squash t d k (P.p (a+u) y)<a+k by unfold squash;split <;> omega)]
      exact ⟨rfl,c⟩
    rw [move_ge (by omega : a≤P.p (a+u) y),squash_hi t k (by omega : d≤P.p (a+u) y),
      squash_hi t k (by omega : d≤P.p (a+u) y+(b-a)),move_ge (by omega : a+k≤P.p (a+u) y+k)]
    exact ⟨by omega,.inr (.inr (by omega))⟩
  have hw := w.width
  rw [show squash t d k a=a by unfold squash;split <;> omega,w.old (by omega : a+u<d+k)]
  rcases Nat.lt_or_ge (P.p (a+u) y) a with sm|lg
  · rw [move_lt sm,move_lt sm,squash_lt td (by omega : P.p (a+u) y<t)]
    exact ⟨rfl,.inl (by omega)⟩
  rw [move_ge lg,move_ge lg,squash_hi t k (by omega : d≤P.p (a+u) y+(b-a))]
  exact ⟨by omega,.inr (.inr (by omega))⟩

theorem matchBack (w : Graft P i d j k t m s) (ok : Watch d t m r a)
    (ab : a<b) (db : d≤b) (bj : b+u≤j) (hy : 0<y) (lo : b+u=j → y<s)
    (eq : (P.graft d j k t s).p (b+k+u) y =
      move (squash t d k a) (b+k-squash t d k a) ((P.graft d j k t s).p (squash t d k a+u) y)) :
    P.p (b+u) y=move a (b-a) (P.p (a+u) y) := by
  obtain ⟨e,cl⟩ := w.moved ok ab db bj hy
  rw [e,show b+k+u=b+u+k by omega,w.cell (by omega) bj hy (by omega)] at eq
  exact (w.clean (by omega) bj hy lo).inj cl w.ti w.left eq

theorem rival (w : Graft P i d j k t m s) (ok : Watch d t m r a)
    (ab : a<b) (db : d≤b) (ord : P.Rival a b) :
    (P.graft d j k t s).Rival (squash t d k a) (b+k) := by
  intro u hu bj st mt y hy er
  rw [graft_n] at bj
  have l : b+u≤j := by omega
  by_cases lo : b+u=j → y≤s
  · rw [show b+k+u=b+u+k by omega,w.cell (by omega) l hy lo,(w.moved ok ab db l hy).1]
    apply squash_mono
    apply ord _ hu (Nat.le_trans l w.endAt) _ _ _ hy
    · intro z hz hz'
      exact w.matchBack ok ab db l hz (by omega) (er _ hz hz')
    · intro v hv hv'
      have e := st _ hv hv'
      rw [show b+k+v=b+v+k by omega,w.cell (by omega : d≤b+v) (by omega) (by omega)
        (by have := w.cut;omega)] at e
      have := w.td
      unfold squash at e;split at e <;> omega
    intro v hv hv' z hz
    exact w.matchBack ok ab db (by omega : b+v≤j) hz (by omega) (mt _ hv hv' _ hz)
  rw [show b+k+u=j+k by omega,w.clear (by omega : s<y)]
  omega

end Graft
end BM.Table
