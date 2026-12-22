import GM.LensSkeleton
import GM.ThinBudget
import GM.PinProof

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
variable {d e : Dart V} {u t : Globe}

namespace Mosaic
variable {m : Mosaic G} {L : Slot → Set V} {l : Link G v r σ L}
open GM19
variable {K H J : Set Globe} {s : V → Spin}

open SCG.Upper Paint Paint.Bare Paint.Pins
variable {Ω : Type} [Preorder Ω] [WellQuasiOrderedLE Ω] {q : Ω} {f : V → Ω}
  {o : SurfaceOrientation Globe}

abbrev scheme (q : Ω) := thinScheme surface connected border q

/-- Only the ternary discs carry data. All wires and all added companion edges
have one common binary colour. -/
def tint (m : Mosaic G) (s : V → Spin) (f : V → Ω) (q : Ω) :
    ColouredPainting (scheme q) where
  Γ := m.slim s
  φ K := if h : K ∈ range (m.hub s) then (f h.choose,4) else (q,1)
  fits := m.frame s
  internal_2_mem _ _ _ _ := mem_univ _
  internal_3_mem _ _ _ _ := mem_univ _
  border_mem _ _ _ p _ := (empty_side border p).elim

theorem tint_hub (m : Mosaic G) (s : V → Spin) (f : V → Ω) (q : Ω) (v : V) :
    (m.tint s f q).φ (m.hub s v) = (f v,4) := by
  have h : m.hub s v ∈ range (m.hub s) := mem_range_self _
  simp only [tint,dite_eq_left h,m.hub_inj s h.choose_spec]

theorem tint_two (m : Mosaic G) (s : V → Spin) (f : V → Ω) (q : Ω) (n : (tilde K).ncard = 2) :
    (m.tint s f q).φ K = (q,1) := by
  have h : K ∉ range (m.hub s) := by
    rintro ⟨v,rfl⟩
    rw [m.hub_three] at n
    contradiction
  simp only [tint,dite_eq_right h]

theorem positive (m : Mosaic G) (a : ∀ v, m.aligned o v (s v)) (f : V → Ω) (q : Ω) :
    Paint.positive o (m.tint s f q) := by
  intro K k n x y z e
  obtain ⟨v,rfl⟩ := m.all_hubs (s := s) k n
  change (m.slim s).γ _ = _ at e
  rw [m.hub_ends] at e
  cases e
  exact m.hub_oriented (a v)

theorem rare (m : Mosaic G) (s : V → Spin) (q : Ω) (f : V → Ω)
    (a : {v | q ≤ f v}.Subsingleton) :
    ∀ p ∈ markers q, Few 2 p (m.tint s f q) := by
  intro p h J j k
  simp only [markers,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · obtain ⟨_,_,n,u⟩ := k 0
    rw [m.tint_two s f q n] at u
    exact (by decide : (3 : Fin 6) ≠ 1) u.2
  have r : ∀ i, ∃ v, q ≤ f v ∧ m.hub s v = J i := by
    intro i
    obtain ⟨k,_,n,u⟩ := k i
    obtain ⟨v,t⟩ := m.all_hubs (s := s) k n
    rw [← t,m.tint_hub] at u
    exact ⟨v,u.1,t⟩
  obtain ⟨v,b,e⟩ := r 0
  obtain ⟨w,c,u⟩ := r 1
  exact (by decide : (0 : Fin 2) ≠ 1) (j (e.symm.trans ((congrArg _ (a b c)).trans u)))

#print axioms rare
#print axioms positive

end Mosaic

end Cubic

end
end SCG.GMT
