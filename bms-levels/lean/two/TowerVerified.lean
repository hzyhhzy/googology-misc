import TowerRead
import TowerQuery
import BMVerified
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

variable {C : Plan}

def Plan.Agrees (C : Plan) (Q : Table 2) : Prop :=
  ∀ i, 0 < i → i ≤ C.width → C.column i = ⟨Q.p i 1,Q.p i 2,Q.depth i 1,Q.depth i 2⟩

theorem formula_correct (w : C.Valid) :
    C.source.Ordinary ∧ C.source.n=C.inputSize ∧ C.output.Standard ∧
    rho C.output = rho C.source ∧
    (∀ Q : Table 2, Q.Standard → rho Q = rho C.source → Q = C.output) ∧
    C.output.n=C.width ∧ C.Agrees C.output := by
  refine ⟨w.ordinary,C.source_n,w.normal.std,(equal_iff_rho.mp w.normal.eq).symm,?_,
    C.output_n,fun _ hi le => column_ok w hi le⟩
  intro Q st eq
  exact (w.normal.unique ⟨st,equal_iff_rho.mpr eq.symm⟩).symm

theorem query_correct (o : P.Ordinary) (e : recognize P=some C) (method : Method) :
    let Q := P.normalize o method
    Q=C.output ∧ Q.n=C.width ∧ C.Agrees Q := by
  obtain ⟨l,rfl⟩ := recognize_iff.mp e
  have f : C.source.normalize o method = C.output :=
    (normalizeWith_correct _ o method).unique l.valid.normal
  exact ⟨f,by rw [f,C.output_n],
    by rw [f];exact fun _ hi le => column_ok l.valid hi le⟩

/-- A fixed height suffices. Each extra six input columns multiplies the
output length plus one by four. -/
theorem exponential (k : Nat) (method : Method) :
    ∃ P : Table 2, ∃ o : P.Ordinary, P.n = 2+6*(k+1) ∧
    recognize P=some ⟨2,k,false⟩ ∧ (P.normalize o method).n = 3*4^(k+1)-1 := by
  let C : Plan := ⟨2,k,false⟩
  have w : C.Web := Or.inl rfl
  have ok : recognize C.source=some C := recognize_iff.mpr ⟨w,rfl⟩
  exact ⟨C.source,w.valid.ordinary,C.source_n,ok,
    (query_correct w.valid.ordinary ok method).2.1⟩

end BM.Table.Tower
