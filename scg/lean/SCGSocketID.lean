import SCGCoreGraph
import SCGExcludeLine

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
open Graph Incidence
namespace LargeCore
variable {p : ℕ} {x y z : LargeCore p}

abbrev Cable (x : LargeCore p) := Set (Dart x.origin)

def cable (x : LargeCore p) (v : Socket x.index) : x.Cable :=
  x.host.line (x.quotient.put v)

theorem described (x : LargeCore p) (v : Socket x.index) :
    x.plan.map.atWire v (x.cable v) := by
  have d := (x.quotient.out v).in_border
  refine ⟨?_,x.quotient.label v⟩
  rcases v with ⟨_|i,b⟩
  · change x.host.line _ ∈ x.host.border (areaOf (capTag _ _) none) at d
    rw [cap_none,border_compl] at d
    exact d
  change x.host.line _ ∈ x.host.border (areaOf (capTag _ _) (some i)) at d
  rw [cap_some] at d
  exact d

theorem cable_active (x : LargeCore p) (v : Socket x.index) : x.cable v ∈ x.core.wire :=
  RegionMap.outside (x.described v)

theorem has_socket {e : x.Cable} (h : e ∈ x.core.wire) : ∃ v, x.cable v = e := by
  obtain ⟨v,r⟩ := RegionMap.has (C := x.plan.map) h
  exact ⟨v,RegionMap.only (x.described v) r⟩

theorem cable_inj (x : LargeCore p) (i : Option x.index) :
    Function.Injective (fun b => x.cable (i,b)) := by
  intro a b l
  exact Fin.ext (((x.described (i,a)).2.symm.trans
    (congrArg (x.plan.map.idx i).port l)).trans (x.described (i,b)).2)

theorem cable_pin {e : x.Cable} {i : x.index} :
    x.core.pin i e ↔ ∃ b, x.cable (some i,b) = e := by
  rw [pin_iff]
  constructor
  · intro h
    let q : Slot := ⟨_,((x.plan.map.leg i).lt h).trans_le (x.plan.map.small i)⟩
    exact ⟨q,RegionMap.only (x.described (some i,q)) ⟨h,rfl⟩⟩
  · rintro ⟨b,rfl⟩
    exact (x.described (some i,b)).1

def idCable (x : LargeCore p) : x.Cable ↪ ℕ :=
  (Fintype.equivFin x.Cable).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

def socket (x : LargeCore p) (i : Option x.index) (k : Slot) :=
  x.idCable (x.cable (i,k))

theorem socket_inj (x : LargeCore p) (i) : Function.Injective (x.socket i) :=
  x.idCable.injective.comp (x.cable_inj i)

theorem socket_eq {i k : Option x.index} {a b : Slot} :
    x.socket i a = x.socket k b ↔ (i,a) = (k,b) ∨ (i,a) = x.graph.mate (k,b) := by
  unfold socket cable
  rw [x.idCable.injective.eq_iff]
  constructor
  · intro h
    rcases line_eq h with h | h
    · exact Or.inl (x.quotient.inj h)
    rw [x.quotient.flip] at h
    exact Or.inr (x.quotient.inj h)
  rintro (h|h)
  · rw [h]
  rw [h,← x.quotient.flip,line_flip]

#print axioms socket_eq
#print axioms cable_pin

end LargeCore

end
end SCG.Upper
