import SCGDiscLoss
import SCGLoomCover
import SCGLoomSink

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
namespace Loom
variable {I L W : Type} {A : Loom I L} {i : I} {s : ℕ}
  [Fintype I] [Fintype L] [Fintype W]

omit [Fintype I] [Fintype L] in
theorem across_limit {V : Type} [Fintype V] {G : Graph V}
    (m : Minor (Clique W) G.Adj) {a : Set V} (h : ∀ j, Meets (m.part j) aᶜ) :
    mass (hits m a) ≤ G.width a := by
  have touch (i : ↥(hits m a)) : ∃ p : ↥(G.rim a), p.val.1 ∈ m.part i := by
    obtain ⟨x,hx,u⟩ := i.property
    obtain ⟨y,hy,v⟩ := h i
    obtain ⟨z,b,w,_,⟨r,e⟩,f,g⟩ := (m.connected i.val).across (P := (· ∈ a)) hx hy u v
    exact ⟨⟨(z,r),mem_rim.mpr ⟨f,show (G.mate (z,r)).1 ∉ a by rwa [e]⟩⟩,b⟩
  choose f h using touch
  have inj : Function.Injective f := by
    intro a b e
    have u := h a
    rw [e] at u
    exact Subtype.ext (m.apart u (h b))
  have z := Fintype.card_le_of_injective f inj
  rwa [mass.subtype,Fintype.card_coe] at z

theorem cross_count (m : Minor (Clique W) A.graph.Adj) (z : A.Trim) (e : A.budget i = s)
    (h : ∀ j, Meets (m.part j) (A.seam.area {i})) :
    mass {j | ¬m.part j ⊆ A.seam.area {i}} ≤ 2*s := by
  let Y := {l // A.src l = i}
  let v : Y → Fin 4 := fun l => ⟨_,(z l.val).1⟩
  have inj : Function.Injective v := fun a b g => Subtype.ext
    (A.unique (a.property.trans b.property.symm) (congrArg Fin.val g))
  have l : Fintype.card Y ≤ 4 := (Fintype.card_le_of_injective v inj).trans_eq (Fintype.card_fin _)
  let f := fun r : Y => hits m (A.seam.branch r.val)
  refine (mass.cover f (r := s/2) ?_ ?_).trans ?_
  · intro r
    have w : 2*A.weight r.val ≤ s :=
      (z r.val).2.trans_eq ((congrArg A.budget r.property).trans e)
    have u : A.graph.width (A.seam.branch r.val) ≤ s/2 := by
      rw [A.seam.width,A.seam_w]; omega
    apply le_trans _ u
    apply across_limit
    intro j
    obtain ⟨x,p,xm⟩ := h j
    refine ⟨x,p,?_⟩
    change x.1 ∉ A.side r.val
    rw [(show x.1 = i from xm).trans r.property.symm]
    exact A.self _
  · intro j t
    obtain ⟨x,p,w⟩ := Set.not_subset.mp t
    have a : i ≠ x.1 := fun g => w (show x.1 = i from g.symm)
    obtain ⟨r,b,y⟩ := A.first a
    exact ⟨⟨r,b⟩,x,p,y⟩
  exact (Nat.mul_le_mul_right (s/2) l).trans (by omega)

omit [Fintype I] [Fintype L] in
theorem port_limit (z : A.Trim) (e : A.budget i = s) :
    Fintype.card (A.T i) ≤ 2*(Scale.m s*Scale.m s)+2*s := by
  let S := A.stamp i
  have cap (x : S.Outer) : x.1.val < 4 ∧ x.2.val < s/2 := by
    have h : x.2.val < A.slots i x.1.val := x.2.isLt
    unfold slots at h
    split at h
    next w =>
      obtain ⟨p,q⟩ := w.choose_spec
      have a := z w.choose
      rw [p] at a
      omega
    omega
  let f : S.Outer → Fin 4 × Fin (s/2) :=
    fun x => (⟨x.1.val,(cap x).1⟩,⟨x.2.val,(cap x).2⟩)
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    obtain rfl : x = y := Fin.ext (congrArg (fun x => x.1.val) h)
    exact congrArg (Sigma.mk x) (Fin.ext (congrArg (fun x => x.2.val) h))
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at b
  have c := S.chords_le.trans_eq (congrArg Scale.m e)
  have r := Nat.mul_le_mul c c
  change Fintype.card (Cord S.chords ⊕ S.Outer) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,←Nat.mul_assoc]
  omega

omit [Fintype L] in
theorem panel_bound (z : A.Trim) (m : Minor (Clique W) A.graph.Adj) (e : A.budget i = s)
    (h : ∀ j, m.part j ⊆ A.seam.area {i}) :
    Fintype.card W*Fintype.card W ≤ 16*Fintype.card W + 102*(Scale.m s*Scale.m s) + 102*s := by
  have j := port_limit z e
  obtain ⟨g⟩ := Panel.solo (A.board.view i) A.full (le_refl (2*Fintype.card (A.T i)))
  have v : mass (A.seam.area {i} \ Set.range (A.board.old i)) ≤ 2*(Scale.m s*Scale.m s)+2*s := by
    rw [Board.area_one]
    exact (A.board.loss _).trans j
  have q := Density.loss g.disc m h
  change _ ≤ _ + 51*mass (A.seam.area {i} \ Set.range (A.board.old i)) at q
  omega

#print axioms panel_bound
#print axioms cross_count

end Loom
end
end SCG.Graph
