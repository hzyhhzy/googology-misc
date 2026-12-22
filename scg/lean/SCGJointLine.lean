import SCGSocketModel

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

def contacts (x : LargeCore p) (u v : ℕ) :=
  ∃ i a b, x.socket i a = u ∧ x.socket i b = v

def atJoint (x : LargeCore p) (u : x.joints) : Socket x.index :=
  ⟨u.property.choose,u.property.choose_spec.choose⟩

theorem picked (x : LargeCore p) (u : x.joints) :
    x.socket (x.atJoint u).1 (x.atJoint u).2 = u.val :=
  u.property.choose_spec.choose_spec

def asLine (x : LargeCore p) (u : x.joints) : x.graph.PhysicalWire :=
  ⟨_,_,Set.mem_univ _,(x.full.used (x.atJoint u)).incident⟩

theorem same_line (x : LargeCore p) {i j : Option x.index} {a b : Slot} :
    x.graph.line (i,a) = x.graph.line (j,b) ↔ x.socket i a = x.socket j b := by
  rw [socket_eq]
  refine ⟨line_eq,?_⟩
  rintro (e|e)
  · rw [e]
  rw [e,line_flip]

theorem asLine_inj (x : LargeCore p) : Function.Injective x.asLine := by
  intro u v h
  apply Subtype.ext
  rw [← x.picked u,← x.picked v,← x.same_line]
  exact congrArg Subtype.val h

theorem incident_asLine (x : LargeCore p) (u : x.joints) (i a)
    (h : x.socket i a = u.val) : x.graph.Incident i (x.asLine u).val := by
  have e : x.graph.line (i,a) = (x.asLine u).val := (x.same_line).mpr
    (h.trans (x.picked u).symm)
  rw [← e]
  exact (x.full.used (i,a)).incident

def lineEmbedding (x : LargeCore p) :
    Minor (fun u v : x.joints => x.contacts u.val v.val) x.graph.knotted :=
  singletonMinor _ _ x.asLine_inj (by
    rintro u v ⟨i,a,b,h,k⟩
    exact Or.inr ⟨_,x.incident_asLine u i a h,x.incident_asLine v i b k⟩)

theorem omit_joints (x : LargeCore p) :
    ¬Nonempty (Minor (Clique (Fin (lineLimit p))) (fun u v : x.joints => x.contacts u.val v.val)) := by
  rintro ⟨m⟩
  exact x.full.no_line_clique x.omitK ⟨m.comp x.lineEmbedding⟩

#print axioms omit_joints

end LargeCore

end
end SCG.Upper
