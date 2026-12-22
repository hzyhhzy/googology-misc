import SCGSeam

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
variable {L : Type} {D : Axis I L} {d : Fabric X T}
namespace Seam
variable {J : Seam d D} {i j : I} {l r : L} {p : Sigma T}
theorem locate (J : Seam d D) (l : L) :
    ∃ (a : Fin (J.w l) ↪ T (D.src l)) (b : Fin (J.w l) ↪ T (D.src (D.rev l))),
      ∀ i, d.peer ⟨_,a i⟩ = ⟨_,b i⟩ := by
  let z := (J.links l).get
  have e (i : Fin (J.w l)) : ∃ x : T (D.src l), z i = ⟨_,x⟩ := by
    have a : (z i).1 = D.src l := J.src l _ (List.get_mem _ _)
    exact ⟨a ▸ (z i).2,by generalize z i = q at *; cases q; simp; exact a⟩
  have g (i : Fin (J.w l)) : ∃ x : T (D.src (D.rev l)), d.peer (z i) = ⟨_,x⟩ := by
    have a : (d.peer (z i)).1 = D.src (D.rev l) := J.dst (List.get_mem _ _)
    exact ⟨a ▸ (d.peer (z i)).2,by generalize d.peer (z i) = q at *; cases q; simp; exact a⟩
  choose a ha using e
  choose b hb using g
  have inj : Function.Injective z := fun _ _ e => (J.nd l).get_inj_iff.mp e
  refine ⟨⟨a,?_⟩,⟨b,?_⟩,?_⟩
  · exact fun i j k => inj (by rw [ha,ha,k])
  · exact fun i j k => inj (d.flip.injective (by rw [hb,hb,k]))
  intro i
  change d.peer ⟨_,a i⟩ = ⟨_,b i⟩
  rw [← ha,hb]

theorem path (J : Seam d D) (l : L) :
    ∃ (a : Fin (J.w l) ↪ T (D.src l)) (b : Fin (J.w l) ↪ T (D.src (D.rev l))),
      ∀ i, d.graph.Adj (d.atV (D.src l) (.inr (a i))) (d.atV (D.src (D.rev l)) (.inr (b i))) := by
  obtain ⟨a,b,h⟩ := J.locate l
  exact ⟨a,b,fun i => ⟨2,(d.terminal2 ⟨_,a i⟩).trans (congrArg d.tip (h i))⟩⟩

#print axioms path

end Seam

end
end SCG.Graph
