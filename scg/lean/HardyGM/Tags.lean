import HardyGM.Basic
import GraphMinor.GM19.FeatureCount

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem option_size {A : Type} [Finite A] : Nat.card (Option A) = Nat.card A + 1 := by
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]

theorem prop_size : Nat.card Prop = 2 := by simp [Nat.card_eq_fintype_card]

theorem sigma_le {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)] {n : ℕ}
    (h : ∀ i, Nat.card (A i) ≤ n) : Nat.card (Sigma A) ≤ Nat.card I * n := by
  let := Fintype.ofFinite I
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp [Nat.card_eq_fintype_card])

theorem union_small {I A : Type} [Finite I] (t : I → Set A) {n : ℕ}
    (h : ∀ i, (t i).Finite) (u : ∀ i, (t i).ncard ≤ n) :
    (⋃ i,t i).ncard ≤ Nat.card I*n := by
  have : ∀ i, Finite (t i) := fun i => (h i).to_subtype
  let f (x : Σ i, t i) := x.2.val
  have p : (⋃ i,t i) ⊆ range f := by
    intro x q
    obtain ⟨i,g⟩ := mem_iUnion.mp q
    exact ⟨⟨i,x,g⟩,rfl⟩
  refine (ncard_le_ncard p (finite_range _)).trans ?_
  have b : (f '' univ).ncard ≤ (univ : Set (Σ i, t i)).ncard := ncard_image_le
  rw [image_univ,ncard_univ] at b
  refine b.trans (sigma_le ?_)
  intro i
  rw [Nat.card_coe_set_eq]
  exact u i

def Words (A : Type) (N : ℕ) : Set (List A) := {l | l.length ≤ N}

theorem words_bound (A : Type) [Finite A] (N : ℕ) :
    (Words A N).ncard ≤ (Nat.card A + 1)^N := by
  let f (l : Words A N) (i : Fin N) := l.val[i.val]?
  have b : Injective f := by
    intro x y k
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    rcases lt_or_ge i N with h|h
    · exact congrFun k ⟨i,h⟩
    rw [List.getElem?_eq_none (le_trans (show x.val.length ≤ N from x.property) h),
      List.getElem?_eq_none (le_trans (show y.val.length ≤ N from y.property) h)]
  have c := Nat.card_le_card_of_injective f b
  rwa [Nat.card_coe_set_eq,Nat.card_fun,Nat.card_fin,option_size] at c

theorem words_fin (A : Type) [Finite A] (N : ℕ) : (Words A N).Finite :=
  List.finite_length_le A N

theorem interval_count (n : ℕ) : (Iic n).ncard = n+1 := by
  have t : Iic n = (Finset.range (n+1) : Set ℕ) := by ext; simp
  rw [t,ncard_coe_finset,Finset.card_range]

def pieceLimit (g m : ℕ) :=
  (g+1)*((g+1)*(((4*m+1)^(2*m)+1)^(2*m)))

theorem arc_count {m : ℕ} (inner : Fin m → Prop) : Nat.card (ArcIx inner) ≤ 2*m := by
  have u := Nat.card_le_card_of_injective (fun a : ArcIx inner => a.val) Subtype.val_injective
  simpa [Nat.card_prod,Nat.card_eq_fintype_card,Nat.mul_comm] using u

theorem piece_count {m M g : ℕ} (inner : Fin m → Prop) (h : m ≤ M) :
    (boundedCodes inner g (Nat.card (ArcIx inner))).ncard ≤ pieceLimit g M := by
  let N := Nat.card (ArcIx inner)
  let A := ArcIx inner × Bool
  let U := Words A N
  have f : Finite U := (words_fin _ _).to_subtype
  let V := Words U N
  let Z := (fun l : List U => l.map Subtype.val) '' V
  have p : boundedCodes inner g N ⊆ Iic g ×ˢ (Iic g ×ˢ Z) := by
    rintro ⟨u,v,L⟩ ⟨k,j,l,r⟩
    refine ⟨k,j,L.attach.map (fun t => ⟨t.1,r t.1 t.2⟩),?_,?_⟩
    · simpa [V,Words] using l
    simp
  have hv : V.Finite := words_fin _ _
  have bound := (ncard_le_ncard p ((finite_Iic _).prod
    ((finite_Iic _).prod (hv.image _))))
  rw [ncard_prod,ncard_prod,interval_count] at bound
  refine bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  have nn : N ≤ 2*M := (arc_count inner).trans (by omega)
  have card : Nat.card A ≤ 4*M := by
    change Nat.card (ArcIx inner × Bool) ≤ _
    rw [Nat.card_prod,show Nat.card Bool = 2 from by simp [Nat.card_eq_fintype_card]]
    change N*2 ≤ _
    omega
  have lo : Nat.card U ≤ (4*M+1)^(2*M) := by
    rw [Nat.card_coe_set_eq]
    exact (words_bound _ _).trans ((Nat.pow_le_pow_left (Nat.succ_le_succ card) N).trans
      (Nat.pow_le_pow_right (by omega) nn))
  exact (ncard_image_le hv).trans ((words_bound _ _).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ lo) N).trans (Nat.pow_le_pow_right (by omega) nn)))

#print axioms piece_count

end Rates.Features
end
end SCG.Hardy
