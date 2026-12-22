import SCGNative

/-! The two independently defined ordinal candidates agree. -/
namespace SCG
open F Buchholz Ordinal
open scoped Ordinal Cardinal
noncomputable section

theorem ot_eq_psi : otOrdinal = candidate :=
  (type_principal ot_E).trans val_E

theorem bms_eq_psi : bmsOrdinal = candidate :=
  ot_eq_bms.symm.trans ot_eq_psi

theorem tree_eq_psi : treeOrdinal = candidate :=
  tree_eq_bms.trans bms_eq_psi

theorem explicit_endpoint :
    bmsOrdinal =
      psi ↑(0 : ℕ) ((Cardinal.aleph ω).ord * ((Cardinal.aleph 3).ord + 1)) := by
  have a : Λ = (Cardinal.aleph ω).ord := Ω_ne (WithTop.coe_lt_top _).ne'
  have b : Ω₃ = (Cardinal.aleph 3).ord := by
    rw [Ω₃,Ω_ne (by decide)]
    change (Cardinal.aleph (↑(3 : ℕ))).ord = _
    simp
  rw [bms_eq_psi,candidate,a,b]

#print axioms ot_eq_psi
#print axioms bms_eq_psi
#print axioms explicit_endpoint

end
end SCG
