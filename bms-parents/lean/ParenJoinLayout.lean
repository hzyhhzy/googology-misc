import ParenLayout
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

variable {L M : Nat → Nat → Prop}

namespace Parallel
variable (w : Parallel P Q p q L)
include w

theorem joinLayout (old : MarkedState P f c' N) (mq : Q.Marked) (cut : ClearAt f p)
    (new : Layout Q q g H)
    (src : ∀ ⦃i⦄, 0<i → i≤q → ∃ k, 0<k ∧ k≤p ∧ c' k=H i)
    (seats : Seats Q (joinColors p q H c') N) : InBounds Q N := by
  have len := w.size
  apply InBounds.build (f := joinEnds p q g f) mq _ (c' := joinColors p q H c') (N := N)
  · refine ⟨seats,?_,?_⟩
    · intro i j hi l n h
      by_cases e : i≤q
      · rw [joinEnds,if_pos e] at h
        have jq := Nat.le_trans h (new.closed hi e)
        rw [joinColors,if_pos e,joinColors,if_pos jq]
        exact new.block hi l jq h
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤i)
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤j)
      rw [joinEnds.after (by omega : 0<u)] at h
      rw [joinColors.after (by omega : 0<u),joinColors.after (by omega : 0<v)]
      exact old.palette.block (by omega) (by omega) (by omega) (by omega)
    intro i j hi l n h e
    by_cases jq : j≤q
    · rw [joinEnds,if_pos (by omega : i≤q)] at h
      rw [joinColors,if_pos (by omega : i≤q),joinColors,if_pos jq] at e
      exact new.aux hi l jq h e
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤j)
    apply w.auxiliary (by omega) n
    rw [joinColors.after (by omega : 0<v)] at e
    by_cases iq : i≤q
    · rw [joinColors,if_pos iq] at e
      obtain ⟨k,hk,kp,ck⟩ := src hi iq
      exact old.palette.aux hk (by omega) (by omega) (by have := cut hk kp;omega) (ck.trans e)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤i)
    rw [joinEnds.after (by omega : 0<u)] at h
    rw [joinColors.after (by omega : 0<u)] at e
    exact old.palette.aux (by omega) (by omega) (by omega) (by omega) e
  intro i hi n
  by_cases iq : i≤q
  · exact (new.house hi iq).map (new.closed hi iq) (fun _ _ e => if_pos e)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤i)
  exact w.house old.mark mq old.tended cut (fun _ h _ => joinEnds.after h) (by omega) n

end Parallel

end BM.Table
