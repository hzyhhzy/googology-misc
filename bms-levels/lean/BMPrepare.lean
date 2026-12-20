import BMPrepCount
namespace BM.Table
set_option autoImplicit false
variable {h a i k : Nat} {P Q U : Table h}

structure Prepared (P : Table h) : Prop where
  ordinary : P.Ordinary
  sheltered : P.SecuredAfter 0

def exponent (h n : Nat) (sparse : Bool := true) :=
  let e := (n-1)*max 1 (h-1)
  if sparse then min (n*(n-1)/2) e else e

theorem prepareAux_correct [R : Rank h] (o : Q.Ordinary)
    (e : Earlier P Q k) (z : Q.SecuredAfter k) (sparse : Bool) :
    let U := P.prepareAux sparse k Q
    U.Prepared ∧ Q ≈ʳ U ∧ U.n = Q.n + P.prepCount sparse k := by
  induction k generalizing Q with
  | zero => exact ⟨⟨o,z⟩,.refl _,rfl⟩
  | succ a ih =>
    obtain ⟨d,eq,len⟩ := (PassAt.start o (show 0 < a+1 by omega) e z).run sparse
    have bef := d.before
    have aft := d.finish
    rw [Nat.add_sub_cancel] at bef aft
    obtain ⟨b,q,t⟩ := ih d.ord bef aft
    dsimp only
    rw [prepareAux,prepCount]
    exact ⟨b,eq.trans q,by rw [t,len];omega⟩

theorem prepare_correct [R : Rank h] (o : P.Ordinary) (sparse : Bool) :
    let Q := P.prepare sparse
    Q.Prepared ∧ P ≈ʳ Q ∧ Q.n = P.n + P.prepCount sparse (P.n-1) ∧
      Q.n-1 ≤ exponent h P.n sparse := by
  have start : P.SecuredAfter (P.n-1) := by
    intro i hi r y _ _ d
    have := d.lt
    have := d.le
    omega
  obtain ⟨b,q,t⟩ := prepareAux_correct (P := P) o
    (fun _ _ _ => ⟨rfl,fun _ _ e => e⟩) start sparse
  dsimp only [prepare]
  refine ⟨b,q,t,?_⟩
  rw [t]
  have h0 := P.prepCount_le sparse (P.n-1)
  have e : (P.n-1)*max 1 (h-1) = (P.n-1)*(h-2)+(P.n-1) := by
    rw [show max 1 (h-1) = h-2+1 by omega,Nat.mul_succ]
  dsimp only [exponent]
  split
  · rename_i he
    subst sparse
    have := prep_sparse o.marked
    omega
  omega

end BM.Table
