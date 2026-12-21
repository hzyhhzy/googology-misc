import ParenTryStep
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A bounded attempt can switch to the ordinary converter once the
whole table passes its stricter input test. No unverified iterate
is ever returned as a completed answer. -/
def markedTrial (r : Nonempty (Rank h)) : Nat → Table h → Option (Table h)
  | 0, _ => none
  | k+1, P =>
    if o : P.Ordinary then some (normalizeWith r P o .auto)
    else
      match P.tryStep with
      | none => none
      | some Q => markedTrial r k Q

theorem markedTrial_correct [R : Rank h] (r : Nonempty (Rank h))
    (mp : P.Marked) (v : markedTrial r k P=some Q) : Normal P Q := by
  induction k generalizing P with
  | zero => simp [markedTrial] at v
  | succ k ih =>
    rw [markedTrial] at v
    split at v
    · rename_i o
      obtain rfl := Option.some.inj v
      exact normalizeWith_correct r o .auto
    rename_i no
    have t := mp.probe (fun s => no s.ordinary)
    cases e : P.tryStep with
    | none => simp [e] at v
    | some X =>
      rw [e] at t v
      have a : Advance P X := t
      have z := ih a.mark v
      exact ⟨z.std,a.rank.trans z.eq⟩

end BM.Table
