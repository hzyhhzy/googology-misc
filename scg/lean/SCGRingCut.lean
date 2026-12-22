import SCGRings

namespace SCG.Graph
noncomputable section
open scoped Classical
open Finset

theorem four_edges {V : Type} [Fintype V] {G : Graph V} {s : Set V}
    {a b c d : Dart V} (ha : G.Out s a) (hb : G.Out s b) (hc : G.Out s c) (hd : G.Out s d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    4 ≤ G.width s := by
  have sub : ({a,b,c,d} : Finset _) ⊆ G.rim s := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact mem_rim.mpr (by assumption)
  have l := card_le_card sub
  simpa [ab,ac,ad,bc,bd,cd,width] using l

namespace Drum
variable {n : ℕ} {s : Set (Pt n)} {b : Bool} {σ : Equiv.Perm (Fin n)}

theorem close_next {P : Fin n → Prop} (h : ∀ i, P i → P (next i)) (i : Fin n) (p : P i) :
    ∀ j : Fin n, P j := by
  let z : Fin n := ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have zero (k : ℕ) (j : Fin n) (e : n = j.val + (k+1)) (hj : P j) : P z := by
    induction k generalizing j with
    | zero =>
      have eq : next j = z := by
        apply Fin.ext
        simp [next,z,show ¬ j.val+1<n by omega]
      exact eq ▸ h j hj
    | succ k ih =>
      exact ih (next j) (by simp [next,show j.val+1<n by omega]; omega) (h j hj)
  have base := zero (n-1-i.val) i (by omega) p
  rintro ⟨m,l⟩
  induction m with
  | zero => exact base
  | succ m ih =>
    let j : Fin n := ⟨m,by omega⟩
    have eq : next j = ⟨m+1,l⟩ := by simp [j,next,l]
    exact eq ▸ h j (ih _)

def Mixed (s : Set (Pt n)) (b : Bool) : Prop :=
  (∃ i, (i,b) ∈ s) ∧ (∃ i, (i,b) ∉ s)

theorem Mixed.boundary (m : Mixed s b) :
    ∃ i, (i,b) ∈ s ∧ (next i,b) ∉ s := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := m
  by_contra! bad
  exact hj (close_next (P := fun x => (x,b) ∈ s) bad i hi j)

theorem Mixed.pair (m : Mixed s b) (σ : Equiv.Perm (Fin n)) :
    ∃ i j, (graph σ).Out s ((i,b),0) ∧ (graph σ).Out s ((j,b),1) := by
  obtain ⟨i,u,v⟩ := m.boundary
  have m' : Mixed sᶜ b := by simpa [Mixed,and_comm] using m
  obtain ⟨j,r,t⟩ := m'.boundary
  exact ⟨i,next j,⟨u,v⟩,⟨not_not.mp t, by rw [edge1]; simpa using r⟩⟩

theorem one_side (l : 4 ≤ n) (k : (graph σ).width s ≤ 3)
    (u : ∀ x ∈ s, x.2 = b) : s.Subsingleton := by
  by_contra bad
  obtain ⟨⟨i,a⟩,hi,⟨j,c⟩,hj,ne⟩ := Set.not_subsingleton_iff.mp bad
  obtain rfl : a = b := u _ hi
  obtain rfl : c = a := u _ hj
  have e : i ≠ j := fun e => ne (by rw [e])
  have cross (t : Fin n) (ht : (t,c) ∈ s) : (graph σ).Out s ((t,c),2) := by
    refine ⟨ht,?_⟩
    intro g
    have f : (!c) = c := u _ g
    cases c <;> cases f
  apply (show ¬ 4 ≤ (graph σ).width s by omega)
  by_cases g : ∃ t, (t,c) ∉ s
  · obtain ⟨p,q,hp,hq⟩ := Mixed.pair ⟨⟨i,hi⟩,g⟩ σ
    exact four_edges hp hq (cross i hi) (cross j hj)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [e])
  have g : ∀ t, (t,c) ∈ s := fun t => not_not.mp (fun u => g ⟨t,u⟩)
  apply four_edges (cross ⟨0,by omega⟩ (g _)) (cross ⟨1,by omega⟩ (g _))
    (cross ⟨2,by omega⟩ (g _)) (cross ⟨3,by omega⟩ (g _))
  all_goals simp [Fin.ext_iff]

theorem one_ring (l : 4 ≤ n) (k : (graph σ).width s ≤ 3)
    (m : ¬ Mixed s b) : s.Subsingleton ∨ sᶜ.Subsingleton := by
  by_cases e : ∃ i, (i,b) ∈ s
  · have z (i) : (i,b) ∈ s := not_not.mp fun h => m ⟨e,i,h⟩
    right
    apply one_side l (b := !b) (σ := σ) (by simpa)
    rintro ⟨i,c⟩ hc
    have g : c ≠ b := fun r => hc (by rw [r]; exact z i)
    cases c <;> cases b <;> simp_all
  left
  apply one_side l k (b := !b)
  rintro ⟨i,c⟩ hc
  have g : c ≠ b := fun r => e ⟨i,by rw [← r]; exact hc⟩
  cases c <;> cases b <;> simp_all

theorem cyclic (σ : Equiv.Perm (Fin n)) (l : 4 ≤ n) : (graph σ).Cyclic := by
  intro s k
  by_cases h : Mixed s false
  · by_cases g : Mixed s true
    · obtain ⟨i,j,p,q⟩ := h.pair σ
      obtain ⟨a,b,r,t⟩ := g.pair σ
      have z := four_edges p q r t (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      omega
    exact one_ring l k g
  exact one_ring l k h

#print axioms cyclic
end Drum
end
end SCG.Graph
