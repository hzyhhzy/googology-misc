import SCGDirection

/-! All incident directions can be made correct in a single projected
subdivision. No requirement that neighbouring parts have adjacent images. -/
namespace SCG.Graph.Atlas
noncomputable section
variable {I J V W : Type} {X : I → Type} {Y : J → Type} {G : Graph V} {H : Graph W}
  {K : ∀ i : I, Graph (X i)} {L : ∀ j : J, Graph (Y j)} {f : V → W}
  {d : Atlas G K} {e : Atlas H L} {P : I → J}

def Placement (d : Atlas G K) (e : Atlas H L) (f : V → W) (P : I → J) : Prop :=
  ∀ i g, Function.RightInverse g (d.site i) → e.At (f ∘ g) (P i)

namespace Placement

theorem exists_placement [Fintype W] [∀ i, Fintype (X i)] (a : Routing G H f)
    (m : d.Flexible) (cyc : ∀ i, (K i).Cyclic) (e : Atlas H L) :
    ∃ P, Placement d e f P := by
  choose g hg using m.section_exists
  have loc (i : I) : ∃ j, e.At (f ∘ g i) j := by
    obtain ⟨lift⟩ := m.lift i _ (hg i)
    exact e.locate (lift.comp a) (cyc i)
  choose P hP using loc
  refine ⟨P,?_⟩
  intro i u hu
  obtain ⟨lift⟩ := m.lift i u hu
  obtain ⟨j,l⟩ := e.locate (lift.comp a) (cyc i)
  have eq := e.same_place l (hP i) (m.agree (f := f) hu (hg i))
  exact eq ▸ l

theorem target_point (h : Placement d e f P) (m : d.Flexible) {i j : I}
    {x : X i} {y : X j} (a : d.Adj i j x y) (ne : P i ≠ P j) :
    ∃ v, d.site i v = x ∧ e.Towards (P i) (P j) (e.site (P i) (f v)) := by
  obtain ⟨g,hg⟩ := m.section_exists j
  obtain ⟨b,c,l⟩ := e.apart (P i) (P j) ne
  obtain ⟨z,hz,r⟩ := (m.core j).avoid (h j g hg) c
  have u : z ≠ y := fun eq => a.symm.noncore (eq ▸ hz)
  have k : e.site (P i) (f (g z)) = b := (l _).resolve_right r
  refine ⟨g z,(a _).mpr ((hg z).trans_ne u),?_⟩
  rw [k]
  exact ⟨c,l⟩

/-- Only directions to neighbours with a different image are constrained. -/
theorem compatible (h : Placement d e f P) (m : d.Flexible) (i : I) :
    ∃ g : X i → V, Function.RightInverse g (d.site i) ∧
      ∀ j x y, d.Adj i j x y → P i ≠ P j → e.Towards (P i) (P j) (e.site (P i) (f (g x))) := by
  have ex (x : X i) : ∃ v, d.site i v = x ∧
      ∀ j y, d.Adj i j x y → P i ≠ P j → e.Towards (P i) (P j) (e.site (P i) (f v)) := by
    by_cases exists_ne : ∃ j y, d.Adj i j x y ∧ P i ≠ P j
    swap
    · obtain ⟨v,hv⟩ := m.onto i x
      exact ⟨v,hv,fun j y a b => (exists_ne ⟨j,y,a,b⟩).elim⟩
    obtain ⟨j,y,a,sep⟩ := exists_ne
    obtain ⟨v,hv,t⟩ := h.target_point m a sep
    refine ⟨v,hv,?_⟩
    intro k z b _
    have eq : j = k := by
      by_contra ne
      obtain ⟨u,w,r⟩ := d.apart j k ne
      obtain ⟨p,l,_⟩ := d.third i x x
      have ej : u = y := by
        obtain ⟨v,vz,vu⟩ := d.third j y u
        have et : d.site k v = w := (r v).resolve_left vu
        have zu := (b v).mp ((a v).mpr vz)
        have hy : d.site j p = y := not_not.mp (fun nu => l ((a p).mpr nu))
        have hz : d.site k p = z := not_not.mp (fun nu => l ((b p).mpr nu))
        rcases r p with hh|hh
        · exact hh.symm.trans hy
        · exact (zu (et.trans (hh.symm.trans hz))).elim
      obtain ⟨v,nz,nw⟩ := d.third k z w
      exact ((a v).mp ((b v).mpr nz)) (((r v).resolve_right nw).trans ej)
    subst k
    exact t
  choose g hg z using ex
  exact ⟨g,hg,fun j x y => z x j y⟩

theorem projected [Fintype W] [∀ i, Fintype (X i)] (h : Placement d e f P)
    (a : Routing G H f) (m : d.Flexible) (reg : ∀ i, (K i).Full)
    (i : I) :
    ∃ g, Nonempty (Routing (K i) (L (P i)) g) ∧
      ∀ j x y, d.Adj i j x y → P i ≠ P j → e.Towards (P i) (P j) (g x) := by
  obtain ⟨g,hg,k⟩ := h.compatible m i
  obtain ⟨u⟩ := m.lift i g hg
  exact ⟨_,⟨(e.part _).project (u.comp a) (reg i) (h i g hg)⟩,k⟩

end Placement
#print axioms Placement.exists_placement
#print axioms Placement.projected
end
end SCG.Graph.Atlas
