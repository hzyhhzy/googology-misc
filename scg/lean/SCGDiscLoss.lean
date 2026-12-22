import SCGDiscPieces

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
namespace Density

variable {V : Type} {G : Graph V} {p q r s : Finset (Set V)}
  {a b c u v : Set V} {x y : V} {i j k : ℕ}

variable {I : Type} {t : Set V} [Fintype V] [Fintype I]

abbrev incidence (G : Graph V) (s : Finset (Set V)) : Finset (Σ _ : Set V, Set V) :=
  s.sigma (nbr G s)

omit [Fintype V] in
theorem score_eq (G : Graph V) (s : Finset (Set V)) :
    Fintype.card ↥(incidence G s) = score G s := by
  rw [Fintype.card_coe,incidence,card_sigma]
  rfl

abbrev Labels (m : Minor (Clique I) G.Adj) (t a : Set V) :=
  I ⊕ ↥(incidence G (pieces m a)) ⊕ Esc t a ⊕ Esc t a

def reads (m : Minor (Clique I) G.Adj) (t a : Set V) (p : I × I) : Labels m t a → Prop
  | .inl i => p = (i,i)
  | .inr (.inl c) => c.val.1 ⊆ m.part p.1 ∧ c.val.2 ⊆ m.part p.2
  | .inr (.inr (.inl e)) =>
    e.1.val ∈ m.part p.1 ∧ (G.mate (e.1.val,e.2)).1 ∈ m.part p.2
  | .inr (.inr (.inr e)) =>
    e.1.val ∈ m.part p.2 ∧ (G.mate (e.1.val,e.2)).1 ∈ m.part p.1

theorem labels (m : Minor (Clique I) G.Adj) (a : Set V) (l : ∀ i, m.part i ⊆ t) :
    Fintype.card I * Fintype.card I ≤
      Fintype.card I + (score G (pieces m a) + (3*mass (t \ a) + 3*mass (t \ a))) := by
  rw [←Fintype.card_prod,←score_eq,←esc_card,←Fintype.card_sum,←Fintype.card_sum,
    ←Fintype.card_sum]
  apply ticket (reads m t a)
  · rintro ⟨i,j⟩
    by_cases e : i = j
    · subst j
      exact ⟨.inl i,rfl⟩
    obtain ⟨x,hx,y,hy,g⟩ := m.edge_of_ne e e
    by_cases u : x ∈ a
    · by_cases v : y ∈ a
      · obtain ⟨b,p,r,k⟩ := through hx u
        obtain ⟨c,q,s,h⟩ := through hy v
        have w : Sigma.mk b c ∈ incidence G (pieces m a) :=
          mem_sigma.mpr ⟨p,mem.mpr ⟨q,x,r,y,s,Or.inr g⟩⟩
        exact ⟨.inr (.inl ⟨_,w⟩),k,h⟩
      obtain ⟨d,z⟩ := g.symm
      exact ⟨.inr (.inr (.inr (⟨y,l _ hy,v⟩,d))),hy,
        show (G.mate (y,d)).1 ∈ m.part i by rwa [z]⟩
    obtain ⟨d,z⟩ := g
    exact ⟨.inr (.inr (.inl (⟨x,l _ hx,u⟩,d))),hx,
      show (G.mate (x,d)).1 ∈ m.part j by rwa [z]⟩
  rintro ⟨i,j⟩ ⟨p,q⟩ (k|c|d|d) u v
  · exact Eq.trans u (Eq.symm v)
  · obtain ⟨b,h⟩ := mem_sigma.mp c.property
    have f := piece_field m a
    exact Prod.ext (same_part (f.conn b).some u.1 v.1)
      (same_part (f.conn (mem.mp h).1).some u.2 v.2)
  · exact Prod.ext (m.apart u.1 v.1) (m.apart u.2 v.2)
  exact Prod.ext (m.apart u.2 v.2) (m.apart u.1 v.1)

/-- Deleting r vertices leaves a disc. The density bound charges
each deleted vertex for at most three new pieces and six directed edges. -/
theorem loss {L : List (Dart V)} (d : G.Disc a L)
    (m : Minor (Clique I) G.Adj) (l : ∀ i, m.part i ⊆ t) :
    Fintype.card I * Fintype.card I ≤ 16*Fintype.card I + 51*mass (t \ a) := by
  have x := piece_count m a l
  have y := disc d (piece_field m a) (fun _ h => piece_le h)
  have z := labels m a l
  omega

#print axioms loss

end Density
end
end SCG.Graph
