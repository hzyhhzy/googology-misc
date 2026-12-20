import BMLoop
/-! Reference, sparse and fast-with-restart normalization. -/
namespace BM.Table
set_option autoImplicit false
variable {h n m i j k W : Nat} {P Q X Y O U V : Table h} {sparse fixed : Bool}


inductive Method
  | reference
  | sparse
  | auto
  | fast (limit : Nat)
deriving DecidableEq, Repr

theorem Ordinary.prepared (o : P.Ordinary) (r : Nonempty (Rank h)) (sparse : Bool) :
    (P.prepare sparse).Prepared := by
  obtain ⟨R⟩ := r
  exact (prepare_correct o sparse).1

def reference (r : Nonempty (Rank h)) (P : Table h) (o : P.Ordinary) (sparse : Bool) :
    Table h :=
  if P.standardB then P
  else referenceLoop r (P.prepare sparse) (P.prepare sparse) (o.prepared r sparse).ready

def quick (r : Nonempty (Rank h)) (P : Table h) (o : P.Ordinary) (W : Nat) : Table h :=
  match fastLoop r W P o with
  | some Q => Q
  | none => reference r P o true

def normalizeWith (r : Nonempty (Rank h)) (P : Table h) (o : P.Ordinary)
    (method : Method) : Table h :=
  match method with
  | .reference => reference r P o false
  | .sparse => reference r P o true
  | .auto => quick r P o (2^(min 32 (exponent h P.n)))
  | .fast W => quick r P o W

structure Normal [Rank h] (P Q : Table h) : Prop where
  std : Q.Standard
  eq : P ≈ʳ Q

variable [R : Rank h] {r : Nonempty (Rank h)}

theorem Normal.ordinary (v : Normal P Q) : Q.Ordinary := v.std.ordinary

theorem Normal.unique (v : Normal P Q) (w : Normal P X) : Q = X :=
  v.std.unique w.std (v.eq.symm.trans w.eq)

theorem Normal.same (v : Normal P Q) (s : P.Standard) : P = Q :=
  s.unique v.std v.eq

theorem referenceLoop_correct (r : Nonempty (Rank h)) (s : Ready O P) :
    Normal P (referenceLoop r O P s) ∧ (referenceLoop r O P s).n ≤ O.widthBound := by
  obtain ⟨ok,_,series⟩ := referenceLoop_steps (W := O.widthBound) r s
  obtain ⟨w,eq,_⟩ := series.reference s
  exact ⟨⟨ok,eq⟩,w.bound⟩

theorem reference_correct (r : Nonempty (Rank h)) (o : P.Ordinary) (sparse : Bool) :
    Normal P (reference r P o sparse) := by
  unfold reference
  split
  · rename_i s;exact ⟨standardB_iff.mp s,.refl _⟩
  have ok := (referenceLoop_correct r (o.prepared r sparse).ready).1
  exact ⟨ok.std,(prepare_correct o sparse).2.1.trans ok.eq⟩

theorem quick_correct (r : Nonempty (Rank h)) (o : P.Ordinary) (W : Nat) :
    Normal P (quick r P o W) := by
  obtain ⟨Q,n,run,h⟩ := fastLoop_steps r W o
  unfold quick
  rcases h with ⟨std,eq⟩|⟨_,_,eq⟩
  · rw [eq];exact ⟨std,(run.fast o).2.1⟩
  rw [eq];exact reference_correct r o _

theorem normalizeWith_correct (r : Nonempty (Rank h)) (o : P.Ordinary) (method : Method) :
    Normal P (normalizeWith r P o method) := by
  cases method with
  | reference | sparse => exact reference_correct r o _
  | auto | fast => exact quick_correct r o _

theorem Normal.width (v : Normal P Q) (o : P.Ordinary) (sparse : Bool) :
    Q.n ≤ (P.prepare sparse).widthBound := by
  have w := (o.prepared ⟨R⟩ sparse).ready
  obtain ⟨ok,l⟩ := referenceLoop_correct ⟨R⟩ w
  have e := (prepare_correct o sparse).2.1
  rw [v.unique ⟨ok.std,e.trans ok.eq⟩]
  exact l

theorem Normal.power (v : Normal P Q) (o : P.Ordinary) : Q.n ≤ 2^(exponent h P.n) := by
  have b := Nat.le_trans (v.width o true) (P.prepare true).widthBound_le
  exact Nat.le_trans b (Nat.pow_le_pow_right (by omega) (prepare_correct o true).2.2.2)

end BM.Table
