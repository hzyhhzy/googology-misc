import HardyGM.Basic

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates

/-- Weights for finite tuples of parameters. -/
class Size (X : Type) where
  tupleSize : X → ℕ
  pool : ℕ → Finset X
  nonempty : ∀ n, (pool n).Nonempty
  mem : ∀ n x, x ∈ pool n ↔ tupleSize x ≤ n

open Size
variable {X Y : Type} [Size X] [Size Y]

instance : Size ℕ where
  tupleSize := id
  pool n := Finset.range (n+1)
  nonempty n := ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
  mem _ _ := Finset.mem_range.trans Nat.lt_succ_iff

instance : Size (X × Y) where
  tupleSize t := max (tupleSize t.1) (tupleSize t.2)
  pool n := (pool (X := X) n) ×ˢ (pool (X := Y) n)
  nonempty n := (nonempty n).product (nonempty n)
  mem _ _ := by rw [Finset.mem_product,mem,mem,max_le_iff]

def Small (s : ℕ → X) := Tame (fun n => tupleSize (s n))

namespace Small
variable {s : ℕ → X} {t : ℕ → Y} {r : ℕ → X × Y} {k : ℕ → ℕ}

theorem fixed (x : X) : Small (fun _ => x) := Tame.const (tupleSize x)

theorem pair (a : Small s) (b : Small t) : Small (fun n => (s n,t n)) := Tame.max a b

theorem left (a : Small r) : Small (fun n => (r n).1) :=
  Tame.of_le a (fun _ => le_max_left ..)

theorem right (a : Small r) : Small (fun n => (r n).2) :=
  Tame.of_le a (fun _ => le_max_right ..)

theorem entry (a : Small k) : Tame k := a

theorem comp (a : Small s) (b : Tame k) : Small (fun n => s (k n)) := Tame.comp a b

theorem of_nat (a : Tame k) : Small k := a

theorem uniform (f : X → ℕ)
    (h : ∀ s : ℕ → X, Small s → Tame (fun n => f (s n))) :
    ∃ g, Tame g ∧ ∀ n x, tupleSize x ≤ n → f x ≤ g n := by
  choose x u v using fun n => Finset.exists_max_image (pool n) f (nonempty n)
  have e : Small x := Tame.var.of_le (fun n => (mem n _).mp (u n))
  exact ⟨_,h x e,fun n y i => v n y ((mem n _).mpr i)⟩

theorem recState (step : ℕ → ℕ → X → X) (a : Small s) (b : Tame k)
    (q : ∀ (p i : ℕ → ℕ) (x : ℕ → X), Tame p → Tame i → Small x →
       Small (fun n => step (p n) (i n) (x n))) :
    Small (fun n => Nat.rec (motive := fun _ => X) (s n) (step n) (k n)) := by
  let price (t : ℕ × ℕ × X) := tupleSize (step t.1 t.2.1 t.2.2)
  obtain ⟨g,j,v⟩ := uniform price (fun _ t =>
    q _ _ _ t.left.entry t.right.left.entry t.right.right)
  exact Tame.recBound tupleSize s step a b j (fun n i x u d e w =>
    v u (n,i,x) (max_le d (max_le e w)))

theorem iterState (step : ℕ → X → X) (a : Small s) (b : Tame k)
    (q : ∀ (p : ℕ → ℕ) (x : ℕ → X), Tame p → Small x →
       Small (fun n => step (p n) (x n))) :
    Small (fun n => (step n)^[k n] (s n)) := by
  have w : ∀ n i, (step n)^[i] (s n) =
      Nat.rec (motive := fun _ => X) (s n) (fun _ => step n) i := by
    intro n i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]
  simp only [w]
  exact recState (fun n _ => step n) a b (fun p _ x u _ z => q p x u z)

end Small
#print axioms Small.recState
#print axioms Small.iterState
end Rates

end
end SCG.Hardy
