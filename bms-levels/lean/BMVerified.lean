import BMConvert
import BMShift
import BMAcc

/-!
Unconditional correctness over the actual ordinal rank of the expansion
relation. All computational witnesses use natural numbers and finite
tables. The rank instance occurs only in the proofs.
-/
namespace BM.Table
set_option autoImplicit false
variable {h n m i j k W : Nat} {P Q X Y O U V : Table h} {sparse fixed : Bool}
variable {f : Nat → Nat → Nat}
variable {fmt out : Format} {method : Method} {A : List (List Nat)}


theorem rankExists (h : Nat) : Nonempty (Rank h) := ⟨ordinalRank⟩

def normalize (P : Table h) (o : P.Ordinary) (method : Method := .auto) : Table h :=
  normalizeWith (rankExists h) P o method

def convert (h n : Nat) (f : Nat → Nat → Nat) (method : Method := .auto)
    (fmt : Format := .numbers) : Option (Table h) :=
  convertWith (rankExists h) method fmt n f

def columns (A : List (List Nat)) (method : Method := .auto) (fmt : Format := .numbers)
    (out : Format := .numbers) : Option (List (List Nat)) :=
  (convert (height A) A.length (cells A) method fmt).map (fun Q => Q.display out)

theorem expansion_values (o : P.Ordinary) (k : Nat) :
    P.basic k = (P.expand k).display .numbers := P.basic_eq o.marked k

theorem normalize_correct (o : P.Ordinary) (method : Method) :
    let Q := P.normalize o method
    Q.Standard ∧ rho Q = rho P ∧ Q.Ordinary ∧
    Q.n ≤ (P.prepare true).widthBound ∧ Q.n ≤ 2^(exponent h P.n) ∧
    (∀ S : Table h, S.Standard → rho S = rho P → S = Q) := by
  have w : Normal P (P.normalize o method) := normalizeWith_correct _ o method
  exact ⟨w.std,(equal_iff_rho.mp w.eq).symm,w.ordinary,w.width o true,w.power o,
    fun _ st same => (w.unique ⟨st,equal_iff_rho.mpr same.symm⟩).symm⟩

theorem normalize_fixed (o : P.Ordinary) (method : Method) :
    P.normalize o method = P ↔ P.Standard := by
  have w : Normal P (P.normalize o method) := normalizeWith_correct _ o method
  exact ⟨fun e => e ▸ w.std,fun s => (w.same s).symm⟩

theorem methods_agree (o : P.Ordinary) (u v : Method) :
    P.normalize o u = P.normalize o v :=
  (normalizeWith_correct (rankExists h) o u).unique (normalizeWith_correct _ o v)

theorem convert_iff :
    convert h n f method fmt = some Q ↔
      ∃ P : Table h, Input fmt n f P ∧ Q.Standard ∧ rho Q = rho P := by
  rw [convert,convertWith_iff]
  constructor
  · rintro ⟨P,r,v⟩
    exact ⟨P,r,v.std,(equal_iff_rho.mp v.eq).symm⟩
  rintro ⟨P,r,st,e⟩
  exact ⟨P,r,st,equal_iff_rho.mpr e.symm⟩

theorem convert_accept :
    (convert h n f method fmt).isSome = true ↔ ∃ P : Table h, Input fmt n f P :=
  convertWith_accept _

theorem numeric_accept :
    (convert h n f method .numbers).isSome = true ↔ ValidNumbers h n f := by
  rw [convert_accept,←readNumbers_accept,Option.isSome_iff_exists]
  exact exists_congr fun _ => input_read.symm

theorem convert_result (v : convert h n f method fmt = some Q) :
    0 < Q.n ∧ Q.n ≤ 2^(exponent h n) ∧
    (∀ out, readInput out h (Q.display out).length (cells (Q.display out)) = some Q) := by
  obtain ⟨P,d,w⟩ := (convertWith_iff _).mp v
  have hn := w.nonempty (d.len.symm ▸ d.cols)
  exact ⟨hn,by rw [←d.len];exact w.power d.ordinary, w.ordinary.read_write d.rows hn⟩

theorem columns_iff {B : List (List Nat)} :
    columns A method fmt out = some B ↔
      ∃ P Q : Table (height A), Input fmt A.length (cells A) P ∧
        Q.Standard ∧ rho Q = rho P ∧ B = Q.display out := by
  rw [columns,Option.map_eq_some_iff]
  constructor
  · rintro ⟨Q,ok,rfl⟩
    obtain ⟨P,r,w,e⟩ := convert_iff.mp ok
    exact ⟨P,Q,r,w,e,rfl⟩
  rintro ⟨P,Q,r,w,e,rfl⟩
  exact ⟨Q,convert_iff.mpr ⟨P,r,w,e⟩,rfl⟩

end BM.Table
