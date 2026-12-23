import FreeDemoteCert
import FreeGuardPairsCheck
import FreeRowCert
import ParenVerified
/-! Feed an accepted local relabelling into the verified marked normalizer. -/
namespace BM.Table.Free
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

variable {L : List Edge} {D : Plan}

def tryRows (P Q : Table h) (L : List Edge) (D : Plan) : Option (Table h) :=
  if pass L D P Q then
    if e : Q.Marked then some (Parents.normalize Q e) else none
  else none

theorem tryRows_correct (e : tryRows P Q L D = some B) :
    B.Standard ∧ rho B = rho P ∧ B.n ≤ 2^((P.n-1)*max 1 h) ∧
      ∀ S : Table h, S.Standard → rho S = rho P → S = B := by
  unfold tryRows at e
  split at e
  · rename_i c
    split at e
    · rename_i m
      cases e
      have a := equal_iff_rho.mp c.rank
      obtain ⟨s,z,_,_,w,u⟩ := Parents.normalize_correct m
      exact ⟨s,z.trans a.symm,by rw [c.2.1];exact w,fun S t k => u S t (k.trans a)⟩
    contradiction
  contradiction

theorem thin_le (e : Thin P Q f) : rho P ≤ rho Q := by
  exact not_lt.mp e.rank

theorem demote_le {P Q : Table (r+1)} {R C : Nat → Nat → Prop}
    (z : Demotion.Cert P Q R C) : rho P ≤ rho Q := by
  exact not_lt.mp z.rank

theorem test_le {P Q : Table (r+1)} {U V : Demotion.Pairs}
    (z : Demotion.test P Q U V) : rho P ≤ rho Q :=
  demote_le z.cert

variable {I J : List Nat} {F : Guard.Finite.Evidence}

theorem guard_le (z : Guard.Finite.accept P Q I F) : rho P ≤ rho Q := by
  exact not_lt.mp z.rank

def path (P Q : Table h) (J : List Nat) : Prop :=
  let g := Guard.Finite.addr J
  g 0 = 0 ∧ g P.n ≤ Q.n ∧
  ∀ i ∈ List.range (P.n+1),
    (∀ j ∈ List.range i, g j < g i) ∧
    ∀ r ∈ List.range (h+1), 0 < r → Chain Q r (g i) (g (P.p i r))

instance : Decidable (path P Q J) := by unfold path; infer_instance

theorem path.emb (z : path P Q J) : Emb P Q (Guard.Finite.addr J) := by
  obtain ⟨e,b,d⟩ := z
  simp only [List.mem_range] at d
  refine ⟨e,b,fun ij hn => (d _ (by omega)).1 _ ij,?_⟩
  intro i hi r hr
  by_cases le : r ≤ h
  · exact (d i (by omega)).2 r (by omega) hr
  rw [P.above (by omega : h < r),e]
  exact .zero _ _ _

theorem path.rank_le (z : path P Q J) (u : Q.Marked) : rho P ≤ rho Q :=
  not_lt.mp (z.emb.rank u)

theorem pairs_le {F : Guard.Pairs.Evidence} (z : Guard.Pairs.accept P Q I F) :
    rho P ≤ rho Q := not_lt.mp z.rank

/-- The two endpoint tables may have different widths. -/
def tryBounds (P A C : Table h) (I J : List Nat) (F : Guard.Pairs.Evidence) :
    Option (Table h) :=
  if Guard.Pairs.accept A P I F ∧ path P C J then
    if u : A.Marked ∧ C.Marked then
      let L := Parents.normalize A u.1
      let R := Parents.normalize C u.2
      if L = R then some L else none
    else none
  else none

theorem tryBounds_correct {F : Guard.Pairs.Evidence} (e : tryBounds P A C I J F = some B) :
    B.Standard ∧ rho B = rho P ∧ B.n ≤ 2^((A.n-1)*max 1 h) ∧
      ∀ S : Table h, S.Standard → rho S = rho P → S = B := by
  unfold tryBounds at e
  split at e
  · rename_i z
    split at e
    · rename_i m
      dsimp only at e
      split at e
      · rename_i v
        cases e
        obtain ⟨s,x,_,_,w,u⟩ := Parents.normalize_correct m.1
        have y := (Parents.normalize_correct m.2).2.1
        have ac : rho A = rho C := x.symm.trans ((congrArg rho v).trans y)
        have ap : rho A = rho P := le_antisymm (pairs_le z.1) ((z.2.rank_le m.2).trans_eq ac.symm)
        exact ⟨s,x.trans ap,w,fun S t k => u S t (k.trans ap.symm)⟩
      contradiction
    contradiction
  contradiction

end BM.Table.Free

#print axioms BM.Table.Free.guard_le
#print axioms BM.Table.Free.pairs_le
#print axioms BM.Table.Free.tryBounds_correct

#print axioms BM.Table.Free.Demotion.Cert.rank
#print axioms BM.Table.Free.demote_le
#print axioms BM.Table.Free.test_le

#print axioms BM.Table.Free.thin_le
#print axioms BM.Table.Free.Related.rank
#print axioms BM.Table.Free.pass.rank
#print axioms BM.Table.Free.tryRows_correct
