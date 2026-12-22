import SCGLane
import SCGFold

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
/-- An interface is an ordered bundle of wires. At the far end
these same wires are exposed in reverse order. -/
structure Seam {L : Type} (d : Fabric X T) (D : Axis I L) where
  links : L → List (Sigma T)
  nd : ∀ l, (links l).Nodup
  thick : ∀ l, 4 ≤ (links l).length
  src : ∀ l p, p ∈ links l → p.1 = D.src l
  orientation : ∀ l, (links l).reverse.map d.peer = links (D.rev l)
  all : ∀ p, (d.peer p).1 ≠ p.1 → ∃ l, p ∈ links l

variable {L : Type} {D : Axis I L} {d : Fabric X T}
namespace Seam
variable {J : Seam d D} {i j : I} {l r : L} {p : Sigma T}
def w (J : Seam d D) (l : L) := (J.links l).length
def run (J : Seam d D) (l : L) := (J.links l).map d.socket
def branch (_J : Seam d D) (l : L) := zone D (Sigma.fst : d.Pt → I) l

theorem endAt (J : Seam d D) (h : p ∈ J.links l) :
    d.peer p ∈ J.links (D.rev l) := by
  rw [← J.orientation]
  exact List.mem_map.mpr ⟨p,List.mem_reverse.mpr h,rfl⟩

theorem dst (J : Seam d D) (h : p ∈ J.links l) :
    (d.peer p).1 = D.src (D.rev l) := J.src _ _ (J.endAt h)

theorem wide (J : Seam d D) (l : L) : 4 ≤ J.w l := J.thick l

@[simp] theorem w_rev (J : Seam d D) (l : L) : J.w (D.rev l) = J.w l := by
  simp [w,← J.orientation l]

@[simp] theorem branch_rev (J : Seam d D) (l : L) :
    J.branch (D.rev l) = (J.branch l)ᶜ := zone_flip D _ l

theorem injective (d : Fabric X T) : Function.Injective d.socket :=
  fun _ _ e => d.tip_inj (congrArg Prod.fst e)

@[simp] theorem run_length (J : Seam d D) (l : L) : (J.run l).length = J.w l :=
  List.length_map _

theorem run_nd (J : Seam d D) (l : L) : (J.run l).Nodup :=
  (J.nd l).map (injective d)

theorem reverse (J : Seam d D) (l : L) : d.graph.backList (J.run l) = J.run (D.rev l) := by
  simp [run,backList,← J.orientation l,List.map_reverse,Function.comp_def]

theorem first (J : Seam d D) {q : Dart d.Pt} (h : q ∈ J.run l) :
    q.1.1 = D.src l ∧ (d.graph.mate q).1.1 = D.src (D.rev l) := by
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp h
  rw [d.travel]
  exact ⟨J.src l p k,J.dst k⟩

theorem member (J : Seam d D) (q : Dart d.Pt) :
    q ∈ J.run l ↔ d.graph.Out (J.branch l)ᶜ q := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := J.first h
    exact ⟨show q.1.1 ∉ D.side l by rw [u]; exact D.self l,
      not_not.mpr (show (d.graph.mate q).1.1 ∈ D.side l by rw [v]; exact D.end_in l)⟩
  rintro ⟨x,y⟩
  have a : q.1.1 ∉ D.side l := x
  have b : (d.graph.mate q).1.1 ∈ D.side l := not_not.mp y
  rcases d.cases_dart q with ⟨i,z,u,rfl⟩|⟨p,rfl⟩
  · rw [(d.view i).follow _ u] at b
    exact (a b).elim
  rw [d.travel] at b
  change (d.peer p).1 ∈ D.side l at b
  change p.1 ∉ D.side l at a
  have n : (d.peer p).1 ≠ p.1 := fun e => a (e ▸ b)
  obtain ⟨r,t⟩ := J.all p n
  rw [J.dst t] at b
  rw [J.src _ _ t] at a
  obtain rfl := D.cut a b
  exact List.mem_map.mpr ⟨_,t,rfl⟩

theorem belt (J : Seam d D) (l : L) : d.graph.Belt (J.branch l)ᶜ (J.run l) :=
  ⟨J.run_nd _,J.member⟩

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]

theorem width (J : Seam d D) (l : L) : d.graph.width (J.branch l) = J.w l := by
  have e : (J.run l).toFinset = d.graph.rim (J.branch l)ᶜ := by
    ext q
    simp [J.member]
  rw [← width_compl,Graph.width,← e,List.toFinset_card_of_nodup (J.run_nd _),J.run_length]

#print axioms width

end Seam

end
end SCG.Graph
