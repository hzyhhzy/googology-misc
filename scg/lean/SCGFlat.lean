import SCGSeamLink
import SCGTreeInduction

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
variable {L : Type} {D : Axis I L} {d : Fabric X T}
namespace Seam
variable {J : Seam d D} {i j : I} {l r : L} {p : Sigma T}
variable {u v : Set I} {c : List L}
def area (_J : Seam d D) (u : Set I) : Set d.Pt := Sigma.fst ⁻¹' u

theorem step (J : Seam d D) {x y : d.Pt} (e : d.graph.Adj x y) :
    Close D.Adj x.1 y.1 := by
  obtain ⟨i,rfl⟩ := e
  have k (p : Dart d.Pt) : Close D.Adj p.1.1 (d.graph.mate p).1.1 := by
    rcases d.cases_dart p with ⟨i,q,h,rfl⟩|⟨z,rfl⟩
    · rw [(d.view _).follow _ h]
      exact Or.inl rfl
    rw [d.travel]
    by_cases w : (d.peer z).1 = z.1
    · exact Or.inl w.symm
    obtain ⟨l,u⟩ := J.all _ w
    exact Or.inr ⟨_,(J.src _ _ u).symm,(J.dst u).symm⟩
  exact k (x,i)

theorem around (J : Seam d D) [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]
    (q : Joined D.Adj u) (m : i ∈ u) {k : ℕ} (bound : ∀ l, D.Front u l → J.w l ≤ k) :
    Around d.graph D Sigma.fst i k (J.area u) := by
  intro t h sub
  obtain ⟨v,z⟩ := h.some
  obtain ⟨l,a,b⟩ := Axis.front_cover q (i := v.1) (sub z)
  refine ⟨l,a.avoids q m,(J.width l).le.trans (bound l a),?_⟩
  have j := h.image Sigma.fst (S := D.Adj) (fun _ _ _ _ r => J.step r)
  have g : Sigma.fst '' t ⊆ D.side l := a.inside j (by
    rintro _ ⟨x,f,rfl⟩; exact sub f) ⟨_,z,rfl⟩ b
  exact fun x w => g ⟨_,w,rfl⟩

def edges (J : Seam d D) (c : List L) := c.flatMap J.run

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]

structure Border (J : Seam d D) (u : Set I) (c : List L) : Prop where
  nd : c.Nodup
  members : ∀ l, l ∈ c ↔ D.Front u l
  sheet : d.graph.Sheet (J.area u) (J.edges c)

def Flat (J : Seam d D) (u : Set I) := ∃ c, J.Border u c

theorem Border.disc (b : J.Border u c) : d.graph.Disc (J.area u) (J.edges c) := by
  apply b.sheet.finish
  intro q h
  obtain ⟨l,k,v⟩ := List.mem_flatMap.mp h
  change (d.graph.mate q).1.1 ∉ u
  rw [(J.first v).2]
  exact ((b.members _).mp k).2

theorem Flat.open_at (h : J.Flat u) (p : D.Front u l) :
    ∃ t, t.Nodup ∧ (∀ r, r ∈ t ↔ D.Front u r ∧ r ≠ l) ∧
      d.graph.Sheet (J.area u) (J.run l ++ J.edges t) := by
  obtain ⟨c,b⟩ := h
  obtain ⟨x,y,rfl⟩ := List.append_of_mem ((b.members _).mpr p)
  have nd := b.nd
  rw [List.nodup_append_comm,List.cons_append,List.nodup_cons] at nd
  refine ⟨y ++ x,nd.2,?_,?_⟩
  · intro r
    rw [← b.members]
    have z := nd.1
    simp only [List.mem_append,List.mem_cons] at *
    grind
  have g : d.graph.Sheet (J.area u) (J.edges x ++ (J.run l ++ J.edges y)) := by
    simpa [edges] using b.sheet
  simpa [edges] using g.rotate

#print axioms Flat.open_at
#print axioms around

end Seam

end
end SCG.Graph
