import SCGCorridor

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable [Fintype V]

structure RimLift (G : Graph V) [Fintype V] (t s : Set V) where
  c : Corridor G t s
  next : ↥(G.border t) ≃ ↥(G.rim s)
  hit : ∀ p (a : G.Out t p), c.Lead p (next ⟨G.line p,a.in_border⟩).val

theorem Interval.lift (a : G.Interval (G.width s) t s) (b : t ⊆ s)
    (e : G.width t = G.width s) : Nonempty (G.RimLift t s) := by
  obtain ⟨v,d⟩ := transfer_flow a
  let c : Corridor G t s := ⟨v,b,d.zero,fun _ h => d.full b (Set.Subset.rfl) le_rfl h⟩
  choose p h k using fun r : ↥(G.rim s) => c.begins (mem_rim.mp r.property)
  let f : ↥(G.rim s) → ↥(G.rim t) := fun r => ⟨p r,mem_rim.mpr (h r)⟩
  have inj : Function.Injective f := by
    intro i j q
    have m : p i = p j := congrArg Subtype.val q
    exact Subtype.ext ((k i).unique (by rw [m]; exact k j))
  let u := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe]; exact e.symm⟩)
  let g := u.trans (G.rimEquiv t)
  refine ⟨⟨c,g.symm,?_⟩⟩
  intro q r
  let i := g.symm ⟨G.line q,r.in_border⟩
  have m : G.line (p i) = G.line q := congrArg Subtype.val (g.apply_symm_apply ⟨_,r.in_border⟩)
  have n := (h i).unique r m
  change c.Lead q i.val
  rw [← n]
  exact k i

namespace RimLift
variable (L : G.RimLift t s)

def matchPort : ↥(G.border t) ≃ ↥(G.border s) :=
  L.next.trans (G.rimEquiv s)

include L in
theorem equal : G.width t = G.width s := by
  have d := Fintype.card_congr ((G.rimEquiv t).trans L.next)
  rwa [Fintype.card_coe,Fintype.card_coe] at d

def down (a : G.Number s) : G.Number t where
  port e := if h : e ∈ G.border t then a.port (L.matchPort ⟨e,h⟩).val else 0
  lt := by
    intro e h
    rw [dif_pos h,L.equal]
    exact a.lt (L.matchPort ⟨e,h⟩).property
  inj := by
    intro e h d m v
    simp only [dif_pos h,dif_pos m] at v
    have k := a.inj (L.matchPort ⟨e,h⟩).property (L.matchPort ⟨d,m⟩).property v
    exact congrArg Subtype.val (L.matchPort.injective (Subtype.ext k))
  cover := by
    intro i k
    obtain ⟨e,h,r⟩ := a.cover i (L.equal ▸ k)
    let d := L.matchPort.symm ⟨e,h⟩
    exact ⟨d.val,d.property,(dif_pos d.property).trans
      ((congrArg (fun x => a.port x.val) (L.matchPort.apply_symm_apply ⟨e,h⟩)).trans r)⟩

end RimLift

end
end SCG.Graph
