import SCGGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Exact conservation for each oriented source edge, including loops. -/
namespace SCG.Graph
open Finset
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}

/-- End going from s to its complement. -/
def Out (G : Graph V) (s : Set V) (p : Dart V) := p.1 ∈ s ∧ (G.mate p).1 ∉ s

theorem Out.used {s : Set V} {p : Dart V} (h : G.Out s p) : G.Used p :=
  fun e => h.2 (by rw [e]; exact h.1)

def rim [Fintype V] (G : Graph V) (s : Set V) : Finset (Dart V) :=
  univ.filter (G.Out s)

@[simp] theorem mem_rim [Fintype V] {s : Set V} {p : Dart V} :
    p ∈ G.rim s ↔ G.Out s p := by simp [rim]

def width [Fintype V] (G : Graph V) (s : Set V) := (G.rim s).card

@[simp] theorem width_compl [Fintype V] (G : Graph V) (s : Set V) :
    G.width sᶜ = G.width s := by
  apply Finset.card_bij (fun p _ => G.mate p)
  · simp [Out,and_comm]
  · exact fun _ _ _ _ e => G.flip.injective e
  · intro p h
    exact ⟨G.mate p,by simpa [Out,and_comm] using h,G.flip p⟩

def bit (p : Prop) : ℤ := if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := if_pos h
theorem bit_false {p : Prop} (h : ¬ p) : bit p = 0 := if_neg h

theorem sum_bit {X : Type} [Fintype X] (P : X → Prop)
    (uniq : ∀ i j, P i → P j → i = j) : ∑ i, bit (P i) = bit (∃ i, P i) := by
  by_cases h : ∃ i, P i
  · rw [bit_true h]
    obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ ne => bit_false fun hj => ne (uniq j i hj hi))]
    exact bit_true hi
  rw [bit_false h]
  exact sum_eq_zero fun i _ => bit_false fun hi => h ⟨i,hi⟩

theorem count_bit {X : Type} [Fintype X] (P : X → Prop) :
    ((univ.filter P).card : ℤ) = ∑ i, bit (P i) := by
  have e := sum_filter (s := univ) P (fun _ => (1 : ℤ))
  simpa [bit] using e

namespace Routing

theorem rev_iff (a : Routing G H f) (q : Dart W) (p : Dart V) :
    a.arc (H.mate q) p ↔ a.arc q (G.mate p) := by
  constructor <;> intro h <;> simpa only [flip_flip] using a.reverse h

theorem local_charge (a : Routing G H f) (w : W) (p : Dart V) :
    (∑ i, bit (a.arc (w,i) p)) - ∑ i, bit (a.arc (w,i) (G.mate p)) =
      bit (w = f p.1) - bit (w = f (G.mate p).1) := by
  rw [sum_bit _ (fun _ _ => a.distinct),sum_bit _ (fun _ _ => a.distinct)]
  by_cases h : w ∈ Set.range f
  · obtain ⟨v,rfl⟩ := h
    rw [a.branch,a.branch,a.inj.eq_iff,a.inj.eq_iff,used_mate]
    by_cases u : G.Used p
    · simp [u,eq_comm]
    · rw [show G.mate p = p from not_not.mp u,sub_self,sub_self]
  have i : (∃ j, a.arc (w,j) p) ↔ ∃ j, a.arc (w,j) (G.mate p) := by
    constructor
    · rintro ⟨_,k⟩; exact a.turn h k
    · rintro ⟨_,k⟩; simpa only [flip_flip] using a.turn h k
  have m (v : V) : w ≠ f v := fun e => h ⟨v,e.symm⟩
  rw [i,bit_false (m p.1),bit_false (m _),sub_self,sub_self]

variable [Fintype W]

def across (a : Routing G H f) (s : Set W) (p : Dart V) :=
  (H.rim s).filter (fun q => a.arc q p)

@[simp] theorem mem_across {a : Routing G H f} {s : Set W} {p : Dart V} {q : Dart W} :
    q ∈ a.across s p ↔ H.Out s q ∧ a.arc q p := by simp [across]

theorem across_sum (a : Routing G H f) (s : Set W) (p : Dart V) :
    ((a.across s p).card : ℤ) = ∑ q, bit (H.Out s q ∧ a.arc q p) := by
  unfold across rim
  rw [filter_filter]
  rw [← count_bit]
  congr 2
  ext q
  simp

theorem sum_at (s : Set W) (x : W) :
    ∑ w, bit (w ∈ s ∧ w = x) = bit (x ∈ s) := by
  rw [sum_bit]
  · simp
  exact fun _ _ h k => h.2.trans k.2.symm

/-- Net labelled flow out of a set of host vertices. -/
theorem flux (a : Routing G H f) (s : Set W) (p : Dart V) :
    ((a.across s p).card : ℤ) - (a.across s (G.mate p)).card =
      bit (f p.1 ∈ s) - bit (f (G.mate p).1 ∈ s) := by
  rw [a.across_sum,a.across_sum,← sum_at s,← sum_at s]
  let b (p : Dart V) (q : Dart W) := bit (q.1 ∈ s ∧ a.arc q p)
  let c (p : Dart V) (q : Dart W) := bit (q.1 ∈ s ∧ (H.mate q).1 ∈ s ∧ a.arc q p)
  have total (r : Dart V) : ∑ q, bit (H.Out s q ∧ a.arc q r) =
      (∑ q, b r q) - ∑ q, c r q := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    by_cases h : q.1 ∈ s <;> by_cases t : (H.mate q).1 ∈ s <;>
      simp [bit,Out,h,t,b,c]
  have rev : ∑ q, c p q = ∑ q, c (G.mate p) q := by
    apply Fintype.sum_equiv (Function.Involutive.toPerm H.mate H.flip)
    intro q
    change c p q = c (G.mate p) (H.mate q)
    simp only [c,a.rev_iff,flip_flip,and_left_comm]
  rw [total,total,rev,sub_sub_sub_cancel_right]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : w ∈ s
  · simp only [b,h,true_and]
    exact a.local_charge _ _
  · simp [b,h,bit]

end Routing
end
end SCG.Graph
