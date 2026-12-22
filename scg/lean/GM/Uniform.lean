import GM.MeterMap

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {b0 : Charge}


def Meter.unit (h : ∀ s x y, D.on s x → D.on s y → R x y) : Meter D R 1 where
  rank := {
    val := fun _ l => if l = [] then 1 else 0
    bound := by
      intro s l _
      split
      · exact one_lt_k _
      exact Ω_pos _
    ctrl := by
      intro s l _
      split
      · exact Hull.one (Ω_pos _)
      exact Hull.zero
    mono := fun _ _ => le_rfl
    step := by
      intro s x l p
      have e : l = [] := by
        cases l with
        | nil => rfl
        | cons y q =>
          have i : y ∈ y::q := List.mem_cons_self ..
          exact (p.bad.2 y i (h s y x (p.tail.all _ i) (p.all _ (List.mem_cons_self ..)))).elim
      rw [e]
      simp }
  cap := fun _ => le_rfl
  ctrl := fun _ => Hull.one (Ω_pos _)

#print axioms Meter.unit

end
end SCG.Upper
