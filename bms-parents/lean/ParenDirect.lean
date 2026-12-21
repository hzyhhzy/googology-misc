import ParenSupply
/-!
An immediate lower-row return is absorbed by the raised
anchor. Induction over the copy count supplies a strict
bound for every term of the longer table.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

def driveRule : Rule h := fun X P a s _ _ z =>
  z = 0 ∧ Drive X P ∧ P.n = a ∧ P.top = s

theorem drive_lifts : StableRule (driveRule (h := h)) := by
  intro X P U V a s p q z u k m _ _ _ _ data safe _ _ lx lp slot mu mv
  obtain ⟨rfl,w,rfl,rfl⟩ := data
  obtain ⟨c,t⟩ := w.slide lx lp safe (fun _ _ e => slot.fixed e) mu mv
  exact ⟨rfl,c,lp.len,t⟩

variable [R : Rank h]

theorem Drive.term (w : Drive X P) (k : Nat) : X.expand k ≺ʳ P := by
  induction k generalizing X P with
  | zero =>
    obtain ⟨D,E,j,f,md,hj,top,desc,old,mask,reb,e⟩ := w.data
    have ht : P.top-1 < D.top := by rw [top];have : 0 < P.top := w.pos;omega
    have eq := take_drop w.left
    rw [expand_zero]
    exact (mask.supply (V := X.drop) ht md w.mp (w.mx.take _) reb old
      (by rw [eq];exact e) (by rw [eq];exact w.same) hj desc).thenBelow (expand_below w.pos.npos _)
  | succ k ih =>
    obtain ⟨V,z,b,old⟩ := w.outer
    obtain ⟨_,j,f⟩ := (ih z).term
    rw [←w.active.after_turn]
    apply f.thenBelow
    apply w.restore (by omega : 0 < j+1)
    · rw [←w.pos.after_turn]
      exact b.expand w.pos.turn (by rw [w.pos.turn_root];omega)
        (fun _ => by rw [w.pos.turn_top];exact Nat.le_refl _) j
    · rw [take_expand (by rw [b.len,turn_n];have := w.pos.wpos;omega : X.n < V.n)]
      exact old
    exact z.mp.expand _

theorem Drive.rank (w : Drive X P) : X ≼ʳ P := .of_terms (fun k _ => w.term k)

theorem drive_bound : JointBound (driveRule (h := h)) := by
  intro P Q a s p q z _ _ _ _ data
  exact data.2.1.rank

theorem Hinge.drive (slot : Hinge X P a s p a) (mx : X.Marked) (mp : P.Marked)
    (w : Drive (X.take p) (P.take a)) (ht : (P.take a).top = s) : X ≼ʳ P :=
  Joint.rank (W := driveRule) (g := 0)
    ⟨slot,mx,mp,slot.ge,rfl,w,Nat.min_eq_left slot.ge,ht⟩ drive_lifts drive_bound

end BM.Table
