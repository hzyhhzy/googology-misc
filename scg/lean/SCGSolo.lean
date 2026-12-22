import SCGPanelDisc
import Mathlib.Data.Finset.Sort

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
theorem Disc.solo [Fintype V] {s : Set V} {a : List (Dart V)} (d : G.Disc s a)
    {k : ℕ} (l : a.length ≤ k) : Nonempty (G.Enclosure s k) := by
  refine ⟨⟨a,d,fun _ => 0,?_,fun _ _ _ _ _ => rfl,?_⟩⟩
  · exact List.pairwise_iff_get.mpr (fun _ _ _ => le_rfl)
  intro i
  by_cases e : i = 0
  · subst i
    have f : a.toFinset = G.rim s := by ext; simp [d.spec]
    have eq : {x | x ∉ s ∧ 0 = (0:ℕ)} = sᶜ := by ext; simp
    rw [eq,width_compl,width,← f,List.toFinset_card_of_nodup d.nd]
    exact l
  have v : G.rim {x | x ∉ s ∧ (0:ℕ) = i} = ∅ := by ext; simp [Out,Ne.symm e]
  rw [width,v]
  simp

namespace Cylinder.Panel
variable {T : Type} {n : ℕ} {P : Panel n T} {a : Site n ⊕ T → V}

theorem listing [Fintype T] (P : Panel n T) :
    ∃ c : List T, P.Sorted c ∧ ∀ t, t ∈ c := by
  letI := LinearOrder.lift' P.pos P.inj
  exact ⟨univ.sort (· ≤ ·),univ.sortedLT_sort.pairwise,by simp⟩

variable [Size n]

theorem trail_length (P : Panel n T) (a : Site n ⊕ T → V) (c : List T) :
    (P.trail a c).length = 2*c.length := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    change (P.pairs a x ++ P.trail a c).length = _
    rw [List.length_append,ih,List.length_cons,show (P.pairs a x).length = 2 from rfl]
    omega

theorem solo [Fintype V] [Fintype T] {k : ℕ} (h : View P.graph G a) (r : G.Full)
    (v : 2*Fintype.card T ≤ k) :
    Nonempty (G.Enclosure (Set.range (a ∘ Sum.inl)) k) := by
  obtain ⟨c,k,m⟩ := P.listing
  apply (old_disc h r k m).solo
  rw [trail_length]
  exact (Nat.mul_le_mul_left 2 k.nd.length_le_card).trans v

#print axioms solo
end Cylinder.Panel

end
end SCG.Graph
