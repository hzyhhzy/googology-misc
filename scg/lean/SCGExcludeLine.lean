import SCGCornerGraph
import SCGDoubleExit
import SCGExclude

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable [Fintype V] [Fintype W] {k : ℕ}

namespace CornerGraph

theorem back (h : H.Full) (cyc : G.Cyclic) (r : G.Full)
    (size : 4 < Fintype.card V) (a : G.Top (graph H)) : G.Top H := by
  obtain ⟨f,⟨m⟩⟩ := a
  let t := (expansion H).torso h
  have inj : Function.Injective (Prod.fst ∘ f) := by
    intro i j e
    let z := (f j).1
    let s := f ⁻¹' fiber Prod.fst z
    have w : G.width s ≤ 3 := (m.width_le _).trans (t.width z)
    rcases cyc s w with b|b
    · exact b e rfl
    have u : mass s ≤ 3 := by
      have q : Set.InjOn (Prod.snd ∘ f) s :=
        fun _ v _ w d => m.inj (Prod.ext (Eq.trans v (Eq.symm w)) d)
      have g := mass.inject (u := Set.univ) _ q (fun _ _ => trivial)
      simpa only [mass.all,Slot,Fintype.card_fin] using g
    have v := mass.compl s
    have d := mass.small b
    omega
  exact ⟨_,⟨t.project m r inj⟩⟩

end CornerGraph

def testPalette (p : ℕ) : Drum.Palette Unit :=
  ⟨1,fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,0,p+3,by omega⟩

def lineLimit (p : ℕ) := Fintype.card ((testPalette p).Space ())

/-- The line graph of a Kₖ-minor-free cubic graph omits an explicit clique
minor. Here line graph adjacency includes the harmless reflexive pairs. -/
theorem Full.no_line_clique (h : H.Full) (a : ¬Nonempty (Minor (Clique (Fin k)) H.Adj)) :
    ¬Nonempty (Minor (Clique (Fin (lineLimit k))) H.knotted) := by
  rintro ⟨m⟩
  let D := testPalette k
  let K := D.control ()
  let i : D.Space () ≃ Fin (lineLimit k) := Fintype.equivFin _
  let c : Minor K.Adj (Clique (Fin (lineLimit k))) :=
    singletonMinor _ i i.injective (fun _ _ _ => em _)
  have v : 4 < Fintype.card (D.Space ()) := by
    change 4 < Fintype.card (Fin D.n × Bool)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have := D.big
    omega
  have r : K.Full := D.kit.full _
  have d : K.Cyclic := D.kit.cyclic _
  have s := (d.linked r).simple_of_large r ((by decide : 2 ≤ 4).trans_lt v)
  have g := s.top ((c.comp m).comp H.edge_minor)
  obtain ⟨u⟩ := D.clash () (CornerGraph.back h d r v g)
  let f : Fin k → Fin D.M := fun x => ⟨x.val,by change x.val < k+3;omega⟩
  have j : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun i : Fin D.M => i.val) e)
  let y : Minor (Clique (Fin k)) (Clique (Fin D.M)) :=
    singletonMinor _ f j (fun _ _ e => Or.inr (j.ne e))
  exact a ⟨y.comp u⟩

#print axioms Full.no_line_clique

end
end SCG.Graph
