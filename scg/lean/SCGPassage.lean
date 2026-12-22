import SCGInterval
import SCGFan

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
open Finset
variable {k : ℕ} {c : Flow G} [Fintype V]

namespace Flow

structure Carries (c : Flow G) (t s : Set V) (k : ℕ) : Prop where
  zero : ∀ x ∈ s, x ∉ t → c.div x = 0
  cut : ∀ v, t ⊆ v → v ⊆ s → ∑ p ∈ G.rim v, c.u p = (k : ℤ)

theorem Carries.full (a : c.Carries t s k) (m : t ⊆ u) (n : u ⊆ s)
    (h : G.width u ≤ k) (d : G.Out u q) : c.u q = 1 := by
  have z := mem_rim.mpr d
  have pos : 0 < (G.rim u).card := card_pos.mpr ⟨q,z⟩
  have l := c.sum_cap ((G.rim u).erase q)
  have v := sum_erase_add (G.rim u) c.u z
  have w := c.cap q
  rw [a.cut _ m n] at v
  rw [card_erase_of_mem z] at l
  unfold width at h
  omega

theorem Carries.more (a : c.Carries t s k) (h : G.Interval (k+1) t s) :
    ∃ d : Flow G, d.Carries t s (k+1) := by
  let b := {z | ∃ x ∈ t, z ∈ c.Basin x}
  have m : t ⊆ b := fun x r => ⟨x,r,c.self_mem x⟩
  have w : ¬ b ⊆ s := by
    intro n
    have e : ∑ q ∈ G.rim b, c.u q = ∑ _q ∈ G.rim b, (1 : ℤ) := by
      apply sum_congr rfl
      intro p k
      obtain ⟨⟨x,r,l⟩,f⟩ := mem_rim.mp k
      exact c.saturated (x := x) ⟨l,fun v => f ⟨x,r,v⟩⟩
    rw [a.cut b m n] at e
    have v : (k : ℤ) = (G.rim b).card := by simpa using e
    have := h b m n
    unfold width at this
    omega
  obtain ⟨y,⟨x,r,⟨i,z⟩⟩,l⟩ := Set.not_subset.mp w
  obtain ⟨d,e,_⟩ := c.augment z
  refine ⟨d,?_,?_⟩
  · intro v k b
    have m : v ≠ x := fun u => b (u.symm ▸ r)
    have n : v ≠ y := fun u => l (u ▸ k)
    simp [e,a.zero v k b,bit,m,n]
  intro v p q
  have u := a.cut v p q
  have g : y ∉ v := fun g => l (q g)
  rw [flux] at u ⊢
  have k' : ∀ z, (if z ∈ v then d.div z else 0) =
      (if z ∈ v then c.div z else 0) + bit (z = x) := by
    intro z
    by_cases o : z ∈ v
    · have d' : z ≠ y := fun b => g (b ▸ o)
      rw [if_pos o,if_pos o,e,bit_false d',sub_zero]
    have d' : z ≠ x := fun b => o (b.symm ▸ p r)
    rw [if_neg o,if_neg o,bit_false d',add_zero]
  simp only [k',sum_add_distrib,u]
  simp [bit]

end Flow

theorem transfer_flow (h : G.Interval k t s) : ∃ d : Flow G, d.Carries t s k := by
  induction k with
  | zero =>
    exact ⟨.zero G,fun _ _ _ => by simp,fun _ _ _ => by simp [Flow.flux]⟩
  | succ k ih =>
    obtain ⟨c,u⟩ := ih (fun v a b => Nat.le_of_succ_le (h v a b))
    exact u.more h

#print axioms transfer_flow

end
end SCG.Graph
