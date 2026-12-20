import BMRising
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}

namespace Rising



theorem finish (w : Rising P Q X Z C G d a s p q e f g r i y z k) (lt : i < z)
    (eq : f i = z) (lead : Lead P r i z) : Protected Q g r i y := by
  have hi : i ≤ a := by rw [(w.large w.hs).1];exact w.early
  have h1 := w.xend w.pair.pos w.early lt (Nat.le_of_eq eq.symm)
  have h2 := (w.record.force w.toPivot w.early h1).1
  have hy := (w.source.actual (by omega)).1
  have lo := w.fromRow
  exact .endpoint (w.ready w.pair.pos hi).1
    ((w.holds w.pair.pos hi h1).2.2.trans hy.symm) w.pair.lt
    (lead.same (fun _ _ => w.fix _) (fun _ ht => w.source.copy (by omega)))

theorem ended (w : Rising P Q X Z C G d a s p q e f g r i y z k) (t : Terminal P i z (r+1)) :
    z = X.n ∧ y = q ∧ p = X.n := by
  have ex := (w.path w.hs).trans w.from_anchor
  have eq : z = X.n := Nat.le_antisymm w.source.upper
    (Nat.le_of_not_gt (fun h => t.last h w.beginX.le ex))
  obtain ⟨hy,hz⟩ := w.source.actual eq
  obtain ⟨_,_,ep,eg,ref⟩ := w.large w.hs
  have no : ¬ P.Active X Z G d := by
    rintro (e|⟨h,sl⟩|⟨hn,stay⟩)
    · contradiction
    · exact ref.noSlip h sl
    have br := ref.cut
    exact t.last (by omega : z < X.n+1) hn
      ((br.cont w.original hn stay).trans ((Chain.step (by rw [br.edge];exact w.from_anchor))
        : Chain P 1 (P.childStart X G) i))
  exact ⟨eq,hy.trans eg.symm,ep.trans (ref.closed no).2.1⟩

theorem terminal (w : Rising P Q X Z C G d a s p q e f g r i y z k) (t : Terminal P i z (r+1)) :
    Protected Q g r i y := by
  obtain ⟨eq,hy,hp⟩ := w.ended t
  have step := w.fromRow
  apply Protected.terminal _ (w.pair.ancestor w.result.marked w.row)
  constructor
  · apply Q.control_unique
    · right
      rw [←w.source.copy step]
      have h := P.at_control (by rw [t.control];omega : P.control z ≠ 0)
      rw [t.control] at h;exact h
    intro u hu
    rw [←w.source.copy (by omega : k ≤ u)]
    exact P.above_control (by rw [t.control];omega)
  intro j hj hu c
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ j by omega)
  have safe : Safe a s 1 i :=
    .of_le (by rw [(w.large w.hs).1];exact w.early) w.one
  exact t.last (by omega : z < p+v) (by have := w.slot.size;omega)
    (w.slot.path hu (by omega) (.inner (by omega)) (.fixed safe) c)

end Rising
end BM.Table
