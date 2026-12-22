import GM.Shift
import GM.OrbitPrice

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open Set SCG.Graph
namespace Ink
variable {X Z : Set (CutNode p)} {n : ℕ}

open Spin
variable {t : Option ℕ → Spin} {f : ℕ → Set ℕ} {g : Option ℕ → Option ℕ}

def order (t : Option ℕ → Spin) : Option (Fin n) → Spin
  | none => 1
  | some i => t (key (some i))

abbrev moving (t : Option ℕ → Spin) (x : LargeCore p) :=
  (action p).roll t (patch x)

theorem positions (t : Option ℕ → Spin) (x : LargeCore p) (i : Option x.index) :
    (moving t x).μ (key i) = List.ofFn (fun k => x.socket i (order t i k)) := by
  rw [moving,Motion.μ,patch,Triple.label_key,Triple.list_key]
  cases i with
  | none => exact ite_eq_right (show ¬ (action p).active ((plate x).label none) from id)
  | some i =>
    rw [Motion.word,ite_eq_left (show (action p).active ((plate x).label (some i)) from trivial)]
    apply List.ext_getElem (by simp)
    intro j b c
    rw [Spin.at3 _ (by simp),List.getElem_ofFn,List.getElem_ofFn]
    rfl

theorem at_pos (a : IsExpansion (moving t x) (patch y) f g)
    {i : Option x.index} {j : Option y.index} (e : g (key i) = key j) (k : Slot) :
    y.socket j ((order t i).symm k) ∈ f (x.socket i k) := by
  let b := (order t i).symm k
  have u : b.val < ((moving t x).μ (key i)).length := by rw [positions];simp
  have v : b.val < ((patch y).μ (g (key i))).length := by rw [e,patch];simp
  have h := a.μ_mem (key i) ((plate x).edge i) b.val u v
  simp only [e,positions,patch,Triple.list_key,List.getElem_ofFn] at h
  change y.socket j b ∈ f (x.socket i (order t i b)) at h
  rwa [show order t i b = k from (order t i).apply_symm_apply k] at h

theorem at_label (a : IsExpansion (moving t x) (patch y) f g)
    {i : Option x.index} {j : Option y.index} (e : g (key i) = key j) :
    (action p).act (t (key i)) ((plate x).label i) ≤ (plate y).label j := by
  have h := a.φ_le _ ((plate x).edge i)
  rwa [e,moving,Motion.φ,patch,patch,Triple.label_key,Triple.label_key] at h

theorem root_match (a : IsExpansion (moving t x) (patch y) f g)
    {i : Option x.index} {j : Option y.index} (e : g (key i) = key j) :
    i = none ↔ j = none := by
  have h := at_label a e
  cases i <;> cases j <;> simp
  all_goals exact (show False from h).elim

theorem get_map (a : IsExpansion (moving t x) (patch y) f g) :
    ∃ φ : x.index → y.index, Function.Injective φ ∧
        ∀ i : Option x.index, g (key i) = key (Option.map φ i) := by
  have get (i : Option x.index) : ∃ j : Option y.index, g (key i) = key j := by
    obtain ⟨j,l⟩ := a.edge_mem _ ((plate x).edge i)
    exact ⟨j,l.symm⟩
  have pick (i : x.index) : ∃ j : y.index, g (key (some i)) = key (some j) := by
    obtain ⟨_|j,e⟩ := get (some i)
    · exact (Option.some_ne_none i ((root_match a e).mpr rfl)).elim
    exact ⟨j,e⟩
  choose φ k using pick
  refine ⟨φ,?_,?_⟩
  · intro i j d
    have h := a.edge_injOn ((plate x).edge (some i)) ((plate x).edge (some j))
      ((k i).trans (by rw [d,k]))
    exact Option.some.inj (key_inj h)
  rintro (_|i)
  · obtain ⟨j,e⟩ := get none
    rw [(root_match a e).mp rfl] at e
    exact e
  exact k i

theorem exchange (b : (action p).sim patch x y) : relates x y := by
  obtain ⟨t,f,g,r⟩ := b
  obtain ⟨φ,inj,e⟩ := get_map r.1
  let a : Shift x y φ := {
    order := order t
    root := rfl
    inj := inj
    branch := f
    support := fun {_} h => r.1.vertex_subset _ h
    separate := fun {_ _} z w h => r.1.vertex_disjoint _ z _ w h
    connect := by
      intro v h
      apply branch_joined r (u := v) h
      rintro _ ⟨i,rfl⟩ l u w a b
      obtain ⟨c,rfl⟩ := ((plate y).at_key i u).mp a
      obtain ⟨d,rfl⟩ := ((plate y).at_key i w).mp b
      cases i with
      | none => exact (l ⟨_,(plate x).edge none,e none⟩).elim
      | some i =>
        refine ⟨i,?_,c,d,rfl,rfl⟩
        rintro ⟨j,rfl⟩
        exact l ⟨_,(plate x).edge (some j),e (some j)⟩
    atPosition := fun i b => at_pos r.1 (e i) b
  }
  exact a.related (fun i => at_label r.1 (e (some i)))

#print axioms exchange

end Ink

end
end SCG.GMT
