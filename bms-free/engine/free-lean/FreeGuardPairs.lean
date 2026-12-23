import FreeGuardCheck
import Std.Data.HashSet.Lemmas
/-!
A polynomial representation of column types. Index h+1 is the label
of the column, and each allowed tuple contains only two row labels.
-/
namespace BM.Table.Free.Guard.Pairs
open Finite (mute tag)
set_option autoImplicit false

abbrev Edge := Nat × Nat × Nat × Nat
abbrev Index := Std.HashSet Edge
abbrev Book := List Edge
abbrev Keys := List Nat
abbrev Evidence := List (Book × Keys)

variable {h r a b s t w v x y m i : Nat} {P Q : Table h}
variable {L : Book} {D : Index} {K : Keys} {c u : Tags}

def read (h v : Nat) (c : Tags) (t : Nat) := if t = h+1 then v else c t

def fits (h r : Nat) (D : Index) (v : Nat) (c : Tags) : Prop :=
  (h+1,h+1,v,v) ∈ D ∧
  ∀ s ∈ List.range (h+1), r ≤ s →
    ∀ t ∈ List.range (h+2), s < t → (s,t,c s,read h v c t) ∈ D

instance : Decidable (fits h r D v c) := by unfold fits; infer_instance

def joined (D : Index) (a v s t x y : Nat) : Prop :=
  ∀ i ∈ [false,true], ∀ j ∈ [false,true],
   (v = 2*a+1 → i ≠ j) → (i ≠ j → v = 2*a+1 ∨ mute v = v) →
   (s,t,shade mute i x,shade mute j y) ∈ D

instance : Decidable (joined D a v s t x y) := by unfold joined; infer_instance

def checks (h r a : Nat) (L : Book) (D : Index) (K : Keys) : Prop :=
  (∀ v ∈ K, mute v ≠ v) ∧
  ∀ e ∈ L,
    let (s,m,x,v) := e
    (s,m,mute x,mute v) ∈ D ∧
    (s = r → m = h+1 → v ∈ K → v ≠ 2*a+1 → x ∈ K) ∧
    (m ≤ h → ∀ f ∈ L,
      let (t,k,y,z) := f
      m ≤ t → k = h+1 → z = v → joined D a v s t x y)

set_option synthInstance.maxSize 2048 in
instance : Decidable (checks h r a L D K) := by unfold checks; infer_instance

abbrev index (L : Book) := Std.HashSet.ofList L
abbrev good (h r a : Nat) (L : Book) (K : Keys) := checks h r a L (index L) K

theorem back {e : Edge} (z : e ∈ index L) : e ∈ L := by simpa [index] using z

theorem good.flip (z : good h r a L K) (q : (s,t,x,y) ∈ index L) :
    (s,t,mute x,mute y) ∈ index L := (z.2 _ (back q)).1

theorem good.shade (z : good h r a L K) (q : (s,t,x,y) ∈ index L) (f : Bool) :
    (s,t,Guard.shade mute f x,Guard.shade mute f y) ∈ index L := by
  cases f
  · exact q
  exact z.flip q

theorem good.splice (z : good h r a L K) (p : (s,m,x,v) ∈ index L)
    (q : (t,h+1,y,v) ∈ index L) (mh : m ≤ h) (mt : m ≤ t)
    {i j : Bool} (f : v = 2*a+1 → i ≠ j) (g : i ≠ j → v = 2*a+1 ∨ mute v = v) :
    (s,t,Guard.shade mute i x,Guard.shade mute j y) ∈ index L := by
  have set : ∀ d : Bool, d ∈ [false,true] := by intro d;cases d <;> simp
  exact (z.2 _ (back p)).2.2 mh _ (back q) mt rfl rfl i (set i) j (set j) f g

theorem fits.edge (e : fits h r D v c) (rs : r ≤ s) (st : s < t) (th : t ≤ h+1) :
    (s,t,c s,read h v c t) ∈ D := by
  exact e.2 s (List.mem_range.mpr (by omega)) rs t (List.mem_range.mpr (by omega)) st

theorem fits.column (e : fits h r D v c) (rt : r ≤ t) (th : t ≤ h+1) :
    (t,h+1,read h v c t,v) ∈ D := by
  rcases Nat.eq_or_lt_of_le th with g|g
  · rw [g,read,if_pos rfl];exact e.1
  have q := e.edge rt g (Nat.le_refl _)
  rw [read,if_neg (by omega : t ≠ h+1)]
  simpa [read] using q

theorem fits.replace (e : fits h r D v c) (q : ∀ s, r ≤ s → s ≤ h → c s = u s) :
    fits h r D v u := by
  refine ⟨e.1,?_⟩
  simp only [List.mem_range]
  intro s hs rs t ht st
  have p := e.edge rs st (by omega)
  rw [q s rs (by omega)] at p
  by_cases k : t = h+1
  · simpa [read,k] using p
  simpa only [read,if_neg k,q t (by omega) (by omega)] using p

theorem fits.drop (e : fits h r (index L) v c) (z : good h r a L K) :
    fits h r (index L) (mute v) (mute ∘ c) := by
  refine ⟨z.flip e.1,?_⟩
  simp only [List.mem_range]
  intro s hs rs t ht st
  have p := z.flip (e.edge rs st (by omega))
  by_cases m : t = h+1
  · simpa [read,m] using p
  simpa [read,m] using p

theorem fits.glue (d : good h r a L K) (e : fits h r (index L) w c)
    (q : fits h r (index L) v u) (rm : r < m) (mh : m ≤ h)
    (a1 : c m = v) {i j : Bool} (a2 : v = 2*a+1 → i ≠ j)
    (a3 : i ≠ j → v = 2*a+1 ∨ mute v = v) :
    fits h r (index L) (shade mute j v)
      (fun s => if s < m then shade mute i (c s) else shade mute j (u s)) := by
  refine ⟨d.shade q.1 j,?_⟩
  simp only [List.mem_range]
  intro s hs rs t ht st
  by_cases lt : t < m
  · have z := d.shade (e.edge rs st (by omega)) i
    have l : s < m := by omega
    have ne : t ≠ h+1 := by omega
    simpa only [read,if_neg ne,if_pos l,if_pos lt] using z
  have x : read h (shade mute j v)
      (fun s => if s < m then shade mute i (c s) else shade mute j (u s)) t =
      shade mute j (read h v u t) := by
    simp only [read,if_neg lt]
    split <;> rfl
  rw [x]
  by_cases l : s < m
  · have z := e.edge rs l (by omega)
    rw [read,if_neg (by omega : m ≠ h+1),a1] at z
    rw [if_pos l]
    exact d.splice z (q.column (by omega) (by omega)) mh (by omega) a2 a3
  rw [if_neg l]
  exact d.shade (q.edge rs st (by omega)) j

def model (rh : r ≤ h) (d : good h r a L K) : Model h r where
  erase := mute
  pin := 2*a+1
  keep v := v ∈ K
  ok := fits h r (index L)
  zero := rfl
  fixed := by intro v;unfold mute;omega
  hot := fun w => d.1 _ w
  fresh := by intro v;unfold mute;omega
  descend := by
    intro v c e k b
    have p := e.column (Nat.le_refl r) (by omega)
    rw [read,if_neg (by omega : r ≠ h+1)] at p
    exact (d.2 _ (back p)).2.1 rfl rfl k b
  read := fun w e => w.replace e
  off := fun w => w.drop d
  join := fun e q rm mh f g b => fits.glue d e q rm mh f g b

end BM.Table.Free.Guard.Pairs
