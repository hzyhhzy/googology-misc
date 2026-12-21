import ParenNormalize
import ParenRead
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Parents

variable {F : Nat → Nat → Nat} {D E : List (List Nat)} {out : Format}

/-- Read absolute addresses, and return the unique same-height standard
representative when the marked path condition holds. -/
def convert (h n : Nat) (F : Nat → Nat → Nat) : Option (Table h) :=
  match e : read h n F with
  | none => none
  | some P => some (normalize P (read_iff.mp e).marked)

/-- Columns are listed left to right, rows from 1 up. Omitted cells are zero. -/
def columns (D : List (List Nat)) (out : Format := .parents) : Option (List (List Nat)) :=
  (convert (height D) D.length (cells D)).map (fun Q => Q.display out)

theorem convert_accept :
    (convert h n F).isSome=true ↔ ∃ P : Table h, Input n F P := by
  unfold convert
  split
  · rename_i e
    constructor
    · intro q;contradiction
    rintro ⟨P,z⟩
    rw [read_iff.mpr z] at e;contradiction
  rename_i P e
  exact ⟨fun _ => ⟨P,read_iff.mp e⟩,fun _ => rfl⟩

theorem convert_iff :
    convert h n F=some Q ↔
      ∃ P : Table h, Input n F P ∧ Q.Standard ∧ rho Q=rho P := by
  unfold convert
  split
  · rename_i e
    constructor
    · intro q;contradiction
    rintro ⟨P,z,_⟩
    rw [read_iff.mpr z] at e;contradiction
  rename_i P e
  have d := read_iff.mp e
  have ok := normalize_correct d.marked
  rw [Option.some.injEq]
  constructor
  · rintro rfl;exact ⟨P,d,ok.1,ok.2.1⟩
  rintro ⟨X,s,v,l⟩
  rw [←d.unique s] at l
  exact (ok.2.2.2.2.2 _ v l).symm

theorem convert_result (v : convert h n F=some Q) :
    0<Q.n ∧ Q.n≤2^((n-1)*h) ∧ Q.Ordinary ∧
    (∀ out, readInput out h (Q.display out).length (cells (Q.display out))=some Q) := by
  obtain ⟨P,d,s,e⟩ := convert_iff.mp v
  have w : Normal P Q := ⟨s,equal_iff_rho.mpr e.symm⟩
  have hn := w.nonempty (d.len.symm ▸ d.cols)
  refine ⟨hn,?_,w.ordinary,w.ordinary.read_write d.rows hn⟩
  have ok := normalize_correct d.marked
  have l := ok.2.2.2.2.1
  rw [Nat.max_eq_right d.rows,d.len] at l
  rw [ok.2.2.2.2.2 _ s e]
  exact l

theorem columns_iff :
    columns D out=some E ↔
      ∃ P Q : Table (height D), Input D.length (cells D) P ∧
        Q.Standard ∧ rho Q=rho P ∧ E=Q.display out := by
  rw [columns,Option.map_eq_some_iff]
  constructor
  · rintro ⟨Q,ok,rfl⟩
    obtain ⟨P,r,w,e⟩ := convert_iff.mp ok
    exact ⟨P,Q,r,w,e,rfl⟩
  rintro ⟨P,Q,r,w,e,rfl⟩
  exact ⟨Q,convert_iff.mpr ⟨P,r,w,e⟩,rfl⟩

end Parents

end BM.Table
