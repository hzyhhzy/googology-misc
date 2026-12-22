import SCGComponents

namespace SCG.Buchholz
open F Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
variable {i j : Idx} {a b t u x y : F} {α β : O}

/-- Ordinal addition on standard terms, retaining a first-root bound
so that prepending larger summands preserves normal form. -/
theorem add_term (nx : OT x) (ny : OT y) :
    ∃ z, OT z ∧ val z = val x + val y ∧ ∀ v, Under v x → Under v y → Under v z := by
  induction x with
  | nil => exact ⟨y,ny,by simp,fun _ _ w => w⟩
  | node i a t _ ih =>
    cases y with
    | nil => exact ⟨_,nx,by simp,fun _ w _ => w⟩
    | node j b u =>
      rcases lt_or_ge (one i a) (one j b) with l|l
      · have r : node i a t < one j b :=
          under_lt (nx.under_of_le (le_refl _)) l
        have g := val_strict nx ny.first r
        have m : val (one j b) ≤ val (node j b u) := by rw [val_one]; exact le_self_add
        exact ⟨_,ny,((val_principal j b).add_eq_right_of_le g m).symm,fun _ _ w => w⟩
      obtain ⟨z,nz,e,f⟩ := ih nx.rest
      have g : Under (one i a) (node j b u) := ⟨l,ny.under.mono l⟩
      refine ⟨node i a z, ⟨nx.hd,nx.args,f _ nx.under g,nz⟩,?_,?_⟩
      · rw [val_node,e,val_node (i := i) (t := t),add_assoc]
      exact fun v m n => ⟨m.1,f v m.2 n⟩

theorem C.term (h : C α ↑(0 : ℕ) β) : ∃ z, OT z ∧ val z = β := by
  apply C.recCases (P := fun b => ∃ z, OT z ∧ val z = b) h
  · intro b l
    rw [Ω_zero] at l
    exact ⟨nil,norm_nil,(Order.lt_one_iff.mp l).symm⟩
  · rintro _ _ _ _ ⟨x,nx,rfl⟩ ⟨y,ny,rfl⟩
    obtain ⟨z,nz,e,_⟩ := add_term nx ny
    exact ⟨z,nz,e⟩
  rintro i _ _ _ g ⟨a,na,rfl⟩
  exact ⟨one i a,norm_one.mpr ⟨(clear_iff na).mpr g,na⟩,val_one⟩

theorem below_psi (l : β < psi ↑(0 : ℕ) α) : ∃ z, OT z ∧ val z = β :=
  (C.of_lt l).term

theorem below_E (l : β < candidate) : ∃ z, OT z ∧ z < E ∧ val z = β := by
  obtain ⟨z,n,rfl⟩ := below_psi (α := Λ * (Ω₃ + 1)) l
  exact ⟨z,n,(val_lt_iff n ot_E).mp (l.trans_eq val_E.symm),rfl⟩

/-- A stronger statement, valid below any standard principal D₀-term. -/
def valueMap (n : OT a) (x : {x : F // OT x ∧ x < a}) : (val a).ToType :=
  Ordinal.ToType.mk ⟨val x.val,val_strict x.property.1 n x.property.2⟩

theorem valueMap_strict (n : OT a) : StrictMono (valueMap n) := by
  intro x y h
  exact Ordinal.ToType.mk.strictMono (show val x.val < val y.val from val_strict x.property.1 y.property.1 h)

theorem valueMap_onto (n : OT (one ↑(0 : ℕ) a)) : Function.Surjective (valueMap n) := by
  intro b
  have l : b.toOrd.val < psi ↑(0 : ℕ) (val a) :=
    lt_of_lt_of_eq b.toOrd.property val_one
  obtain ⟨z,g,e⟩ := below_psi l
  have u := (val_lt_iff g n).mp (e.trans_lt b.toOrd.property)
  refine ⟨⟨z,g,u⟩,?_⟩
  unfold valueMap
  have m : (⟨val z,val_strict g n u⟩ : Set.Iio (val (one ↑(0 : ℕ) a))) = b.toOrd :=
    Subtype.ext e
  rw [m]
  exact Ordinal.ToType.mk.apply_symm_apply b

def valueIso (n : OT (one ↑(0 : ℕ) a)) :
    ((· < ·) : {x : F // OT x ∧ x < one ↑(0 : ℕ) a} → _ → Prop) ≃r
      ((· < ·) : (val (one ↑(0 : ℕ) a)).ToType → _ → Prop) :=
  RelIso.ofSurjective (RelEmbedding.ofMonotone (valueMap n) (fun _ _ h => valueMap_strict n h))
    (valueMap_onto n)

theorem type_principal (n : OT (one ↑(0 : ℕ) a))
    [IsWellOrder {x : F // OT x ∧ x < one ↑(0 : ℕ) a} (· < ·)] :
    Ordinal.type ((· < ·) : {x : F // OT x ∧ x < one ↑(0 : ℕ) a} → _ → Prop) =
      val (one ↑(0 : ℕ) a) :=
  (valueIso n).ordinalType_congr.trans (Ordinal.type_toType _)

#print axioms below_E
#print axioms type_principal
end
end SCG.Buchholz
