import BMShelter
/-!
Both preprocessing schedules are computed on the original table.
In the sparse schedule row r+1 is protected only if a match actually
exists in the input. Its discovery is a finite search.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

def partner (P : Table h) (i r : Nat) :=
  lastHit (fun x => decide (r < h ∧ 0 < i ∧ i < x ∧ Chain P r x i ∧ P.p i (r+1) = P.p x (r+1))) P.n

theorem partner_le (P : Table h) (i r : Nat) : P.partner i r ≤ P.n := lastHit.le _ _

theorem partner_spec (hx : 0 < P.partner i r) : Pair P r i (P.partner i r) := by
  have e := of_decide_eq_true (lastHit.hit hx)
  exact ⟨e.1,e.2.1,e.2.2.1,P.partner_le _ _,e.2.2.2.1,e.2.2.2.2⟩

theorem risk_iff : 0 < P.partner i r ↔ P.Risk i r := by
  refine ⟨fun hx => ⟨_,partner_spec hx⟩,?_⟩
  rintro ⟨x,z⟩
  have hx := Nat.lt_trans z.pos z.lt
  exact Nat.lt_of_lt_of_le hx (lastHit.maximal hx z.le
    (decide_eq_true (show r < h ∧ 0 < i ∧ i < x ∧ Chain P r x i ∧ P.p i (r+1) = P.p x (r+1)
      from ⟨z.row,z.pos,z.lt,z.path,z.eq⟩)))

instance : Decidable (P.Risk i r) := decidable_of_iff _ risk_iff

def scheduled (P : Table h) (sparse : Bool) (a r : Nat) :=
  !sparse || decide (P.Risk a r)

def pass (P : Table h) (sparse : Bool) (a : Nat) : Nat → Table h → Table h
  | 0, Q => Q
  | k+1, Q => pass P sparse a k (if P.scheduled sparse a (k+1) then
        Q.separate a (k+2) (Q.splitEnd a (k+2)) else Q)

def passCount (P : Table h) (sparse : Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => passCount P sparse a k + (P.scheduled sparse a (k+1)).toNat

def prepareAux (P : Table h) (sparse : Bool) : Nat → Table h → Table h
  | 0, Q => Q
  | a+1, Q => prepareAux P sparse a (P.pass sparse (a+1) (P.incoming (a+1)-2) Q)

def prepare (P : Table h) (sparse : Bool := false) := P.prepareAux sparse (P.n-1) P

def Earlier (P Q : Table h) (a : Nat) :=
  ∀ ⦃i⦄, 0 < i → i ≤ a → Q.incoming i = P.incoming i ∧
    ∀ ⦃r⦄, 0 < r → Q.Risk i r → P.Risk i r

def SecuredAfter (Q : Table h) (a : Nat) := ∀ ⦃i⦄, a < i → Q.Sheltered i

structure PassAt (P Q : Table h) (a k : Nat) : Prop where
  ord : Q.Ordinary
  pos : 0 < a
  before : Earlier P Q (a-1)
  after : Q.SecuredAfter a
  bunch : k ≤ Q.incoming a-2
  atA : ∀ ⦃r⦄, 0 < r → r+1 < Q.incoming a → Q.Risk a r → r ≤ k ∧ P.Risk a r

namespace PassAt

theorem start (o : Q.Ordinary) (ha : 0 < a)
    (e : Earlier P Q a) (z : Q.SecuredAfter a) :
    PassAt P Q a (P.incoming a-2) := by
  have d := e ha (Nat.le_refl _)
  exact ⟨o,ha,fun _ hi _ => e hi (by omega),z,by rw [d.1];omega,
    fun _ hr ht q => ⟨by rw [d.1] at ht;omega,d.2 hr q⟩⟩

theorem skip (w : PassAt P Q a (k+1)) (e : ¬P.Risk a (k+1)) : PassAt P Q a k := by
  refine ⟨w.ord,w.pos,w.before,w.after,by have := w.bunch;omega,?_⟩
  intro r hr he z
  obtain ⟨x,y⟩ := w.atA hr he z
  exact ⟨by have : r ≠ k+1 := fun eq => e (eq ▸ y);omega,y⟩

theorem divide (w : PassAt P Q a (k+1)) (d : Split Q U a (k+2) l) : PassAt P U a k := by
  have hp := w.pos
  refine ⟨d.ordinary,w.pos,?_,?_,by rw [d.anchor];omega,?_⟩
  · intro i hi hi'
    have e := w.before hi hi'
    exact ⟨(d.earlier hi (by omega)).trans e.1,
      fun _ hr v => e.2 hr (d.risk (by omega) hr (by omega) v)⟩
  · intro i hi
    by_cases e : i = a+1
    · subst i
      exact d.tipped (fun r hr h' z => by have := (w.atA (by omega) h' z).1;omega)
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact d.shelter (by omega) (w.after (by omega))
  intro r hr he z
  rw [d.anchor] at he
  have := w.bunch
  exact ⟨by omega,(w.atA hr (by omega) (d.risk (Nat.le_refl _) hr (by omega) z)).2⟩

theorem finish (w : PassAt P Q a 0) : Q.SecuredAfter (a-1) := by
  intro i hi
  by_cases e : a < i
  · exact w.after e
  rw [show i = a by omega]
  intro r y hr he d
  have := (w.atA hr he ⟨_,d⟩).1
  omega

theorem run [R : Rank h] (w : PassAt P Q a k) (sparse : Bool) :
    let U := P.pass sparse a k Q
    PassAt P U a 0 ∧ Q ≈ʳ U ∧ U.n = Q.n + P.passCount sparse a k := by
  induction k generalizing Q with
  | zero => exact ⟨w,.refl _,rfl⟩
  | succ k ih =>
    dsimp only
    rw [pass,passCount]
    by_cases pick : P.scheduled sparse a (k+1) = true
    · rw [if_pos pick,pick]
      have b := w.bunch
      have d := (Divider.find w.ord w.pos (Nat.succ_pos (k+1)) (by omega)).run
      obtain ⟨c,e,len⟩ := ih (w.divide d)
      exact ⟨c,d.rank.trans e,by rw [len,d.len];simp;omega⟩
    rw [if_neg pick,Bool.eq_false_iff.mpr pick]
    have no : ¬P.Risk a (k+1) := fun e => pick (by simp [scheduled,e])
    simpa only [Bool.toNat_false,Nat.add_zero] using ih (w.skip no)

end PassAt
end BM.Table
