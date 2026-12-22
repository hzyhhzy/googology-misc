import GM.Routes

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
theorem unused (B : Set V) (h : B.ncard ≤ 2) (f : Slot → Set V)
    (k : Pairwise (fun i j => Disjoint (f i) (f j))) : ∃ i, Disjoint (f i) B := by
  by_contra! t
  choose y a b using fun i => not_disjoint_iff.mp (t i)
  have g : Function.Injective y := by
    intro i j e
    by_contra n
    exact disjoint_left.mp (k n) (a i) (e.symm ▸ a j)
  have q : (range y).ncard ≤ B.ncard := ncard_le_ncard (range_subset_iff.mpr b)
  rw [← image_univ,ncard_image_of_injective _ g,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at q
  omega

theorem Sound.spread (g : Sound G) (h : B.ncard ≤ 2)
    {P : V → Prop} (step : ∀ x ∉ B, ∀ y ∉ B, G.Adj x y → P x → P y)
    (x : V) (o : x ∉ B) (a : P x) (y : V) (b : y ∉ B) : P y := by
  by_cases n : x = y
  · exact n ▸ a
  obtain ⟨σ,L,l⟩ := g.paths n
  obtain ⟨i,u⟩ := unused B h L l.sep
  rcases (l.each i).route with ⟨e,_⟩|⟨c,d,w⟩
  · exact step x o y b ⟨i,e⟩ a
  have away : ∀ z ∈ L i, z ∉ B := fun _ t => disjoint_left.mp u t
  exact step _ (away _ d) _ b (adj _ _ _).symm (w.go P
    (fun _ i _ j => step _ (away _ i) _ (away _ j))
    _ c (step _ o _ (away _ c) (adj _ _ _) a) _ d)

theorem Sound.opened (g : Sound G) (h : B.ncard ≤ 2) : Joined G.Adj Bᶜ := by
  have e : B ≠ univ := by
    intro k
    rw [k,ncard_univ,Nat.card_eq_fintype_card] at h
    have := g.size
    omega
  exact ⟨nonempty_compl.mpr e,fun _ => g.spread h⟩

theorem Sound.whole (g : Sound G) : Joined G.Adj univ := by
  simpa using g.opened (B := ∅) (by simp)

theorem Sound.small (g : Sound G) (h : A.ncard ≤ 3) (d : G.width A ≤ 3) :
    A.Subsingleton := by
  refine (g.cyclic A d).resolve_right fun q => ?_
  have k := ncard_union_le A Aᶜ
  rw [union_compl_self,ncard_univ,Nat.card_eq_fintype_card] at k
  have := ncard_le_one_iff_subsingleton.mpr q
  have := g.size
  omega

theorem Sound.triangle (g : Sound G) (u : G.Adj x y) (w : G.Adj y z) (s : G.Adj z x) :
    False := by
  let A := ({x,y,z} : Set V)
  have b : A.ncard ≤ 3 :=
    (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_pair (g.diff w)).le))
  have d : x ∈ A := by simp [A]
  have e : y ∈ A := by simp [A]
  have f : z ∈ A := by simp [A]
  apply g.diff u
  refine g.small b ((width_of_twice ?_).trans ?_) d e
  · rintro v (rfl|rfl|m)
    · exact TwiceIn.neighbors u s.symm (g.diff w) e f
    · exact TwiceIn.neighbors u.symm w (g.diff s).symm d f
    obtain rfl : v = z := m
    exact TwiceIn.neighbors s w.symm (g.diff u) d e
  rwa [← mass.subtype,Set.fintypeCard_eq_ncard]

#print axioms Sound.spread
#print axioms Sound.triangle

end Cubic

end
end SCG.GMT
