import GM.FirstRule

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

open Queue

abbrev SlotCost := ℕ × O

/-- A spare slot may be left in the list when a long side disappears.
Distinct surviving sides always have distinct slots. -/
structure Slots (P : Frame j) (I : Type) where
  pool : List SlotCost
  sorted : Sorted Prod.snd pool
  valid : ∀ t ∈ pool, t.2 < κo (j+1) ∧ ∀ s, Hull Λ (P.names s) t.2
  place : I → SlotCost
  mem : ∀ i, place i ∈ pool
  inj : Function.Injective place

namespace Slots
variable {I J : Type}
variable (L : Slots P I)

def value := score (j+1) Prod.snd L.pool

def cost (i : I) := (L.place i).2

theorem bound : L.value < κo (j+2) :=
  score_bound fun _ m => (L.valid _ m).1

theorem ctrl (s : P.Pt) : Hull Λ (P.names s) L.value := by
  unfold value
  suffices ∀ l : List SlotCost, (∀ t ∈ l, t.2 < κo (j+1) ∧ ∀ s, Hull Λ (P.names s) t.2) →
      Hull Λ (P.names s) (score (j+1) Prod.snd l) from this L.pool L.valid
  intro l
  induction l with
  | nil => exact fun _ => Hull.zero
  | cons t l ih =>
    intro v
    have u := v t (List.mem_cons_self ..)
    exact ((u.2 s).psi (u.1.trans (below_limit _)).le (.base u.1)).add
      (ih fun _ m => v _ (List.mem_cons_of_mem _ m))

def pull {Q : Frame j} (f : Base P Q) : Slots Q I :=
  ⟨L.pool,L.sorted,fun t v => ⟨(L.valid t v).1,
    fun s => ((L.valid t v).2 (f.atP s)).mono le_rfl (f.names _)⟩,L.place,L.mem,L.inj⟩

def keep (f : J → I) (e : Function.Injective f) : Slots P J :=
  ⟨L.pool,L.sorted,L.valid,L.place ∘ f,fun _ => L.mem _,L.inj.comp e⟩

def start [Fintype I] (P : Frame j) (r : I → O)
    (v : ∀ i, r i < κo (j+1) ∧ ∀ s, Hull Λ (P.names s) (r i)) :
    Slots P I := by
  let f := fun i => ((Fintype.equivFin I i).val,r i)
  let a := Finset.univ.toList.map f
  refine ⟨order Prod.snd a,Queue.sorted _ _,?_,f,?_,?_⟩
  · intro t m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (mem_sort.mp m)
    exact v i
  · exact fun i => mem_sort.mpr (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  intro i k e
  exact (Fintype.equivFin I).injective (Fin.ext (congrArg Prod.fst e))

theorem fresh : ∃ n, ∀ t ∈ L.pool, t.1 < n := by
  refine ⟨L.pool.toFinset.sup Prod.fst + 1,fun t m => Nat.lt_succ_of_le ?_⟩
  exact Finset.le_sup (f := Prod.fst) (List.mem_toFinset.mpr m)

#print axioms start
#print axioms bound

end Slots

end
end SCG.Upper
