import SCGDivision

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
open Finset
variable [Fintype V] {σ : V → I} {i j : I}

namespace Cells

theorem independent_exit (r : Solid σ t) (d : ¬ContainsPair G σ t)
    (u : areaOf σ i ⊆ t) : G.rim (areaOf σ i) ⊆ G.rim t := by
  intro p k
  have m := mem_rim.mp k
  refine mem_rim.mpr ⟨u m.1,fun b => ?_⟩
  refine d ⟨i,σ (G.mate p).1,fun q => m.2 q.symm,u,fun _ y => r.shift b y.symm,?_⟩
  exact ⟨p.1,m.1,_,rfl,Or.inr ⟨p.2,rfl⟩⟩

variable (h : G.Cells σ)
include h

theorem exit [Nontrivial I] (i : I) : ∃ p, G.Out (areaOf σ i) p := by
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨x,r⟩ := (h.unit j).1.some
  have a := positive_width h.connected (h.unit i).1.some
    ⟨x,fun w => ne (Eq.trans (Eq.symm r) w)⟩
  obtain ⟨p,v⟩ := card_pos.mp a
  exact ⟨p,mem_rim.mp v⟩

theorem narrow_pair [Fintype I] [Nontrivial I] (ne : i ≠ j)
    (a : Touches G.Adj (areaOf σ i) (areaOf σ j))
    (b : G.width (areaOf σ i ∪ areaOf σ j) ≤ 3) : Fintype.card I ≤ 5 := by
  let s := areaOf σ i ∪ areaOf σ j
  have d : ¬ContainsPair G σ sᶜ :=
    h.one_side ⟨i,j,ne,Set.subset_union_left,Set.subset_union_right,a⟩ b
  have r := ((solid_area σ i).union (solid_area σ j)).compl
  let f := fun p : Dart V => σ p.1
  have k : (univ : Finset I) ⊆ insert i (insert j ((G.rim sᶜ).image f)) := by
    intro l _
    rw [mem_insert,mem_insert]
    by_cases u : l = i
    · exact Or.inl u
    by_cases v : l = j
    · exact Or.inr (Or.inl v)
    have m : areaOf σ l ⊆ sᶜ :=
      fun _ y e => e.elim (fun z => u (Eq.trans (Eq.symm y) z)) (fun z => v (Eq.trans (Eq.symm y) z))
    obtain ⟨p,w⟩ := h.exit l
    exact Or.inr (Or.inr (mem_image.mpr
      ⟨p,independent_exit r d m (mem_rim.mpr w),w.1⟩))
  have v : (G.rim sᶜ).card ≤ 3 := by change G.width sᶜ ≤ 3; rw [width_compl]; exact b
  have l := (card_le_card k).trans (card_insert_le ..)
  have c := card_insert_le j ((G.rim sᶜ).image f)
  have u : ((G.rim sᶜ).image f).card ≤ 3 := card_image_le.trans v
  rw [card_univ] at l
  omega

theorem cubic [Fintype I] (l : 5 < Fintype.card I) (i : I) :
    G.width (areaOf σ i) = 3 := by
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p,k⟩ := h.exit i
  let j := σ (G.mate p).1
  have e : i ≠ j := fun v => k.2 v.symm
  have a : Touches G.Adj (areaOf σ i) (areaOf σ j) :=
    ⟨p.1,k.1,_,rfl,Or.inr ⟨p.2,rfl⟩⟩
  have m := width_join (disjoint_area e) a
  have b := (h.unit j).2
  have c := (h.unit i).2
  have n : 3 < G.width (areaOf σ i ∪ areaOf σ j) :=
    Nat.lt_of_not_ge (fun v => l.not_ge (h.narrow_pair e a v))
  omega

#print axioms cubic
end Cells

end
end SCG.Graph
