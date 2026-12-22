import HardyGM.Amounts

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open Queue
namespace Pool
variable {I J : Type} {L : Slots P I} {K : Slots P J}

theorem sub_score {l m : List SlotCost} (v : l.Sublist m) :
    score k Prod.snd l ≤ score k Prod.snd m := by
  induction v with
  | slnil => exact le_rfl
  | cons _ _ ih => exact ih.trans le_add_self
  | cons_cons _ _ ih => exact add_le_add_right ih _

/-- Discarding spare slots cannot increase the score. This is enough to
    control the pool length after every split, even when the original
    existential construction does not bound its spare slots. -/
theorem clamp [Fintype I] (L : Slots P I) :
    ∃ K : Slots P I, K.value ≤ L.value ∧ (∀ i, K.cost i = L.cost i) ∧
      K.pool.length ≤ Fintype.card I ∧
      ∀ t ∈ K.pool, ∃ i, t.2 = L.cost i := by
  let V := Finset.univ.image L.place
  let r := (L.pool.filter fun t => decide (t ∈ V)).dedup
  have sub : r.Sublist L.pool := (List.dedup_sublist _).trans List.filter_sublist
  have mem (i : I) : L.place i ∈ r := by
    simp only [r,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
    exact ⟨L.mem i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have cap (t : SlotCost) (q : t ∈ r) : t ∈ V :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp q)).2
  let K : Slots P I := ⟨r,List.Pairwise.sublist sub L.sorted,
    fun t q => L.valid t (sub.subset q),L.place,mem,L.inj⟩
  refine ⟨K,sub_score sub,fun _ => rfl,?_,?_⟩
  · change r.length ≤ _
    have e : r.toFinset ⊆ V := fun t q => cap t (List.mem_toFinset.mp q)
    rw [← List.toFinset_card_of_nodup (show r.Nodup from List.nodup_dedup _)]
    exact (Finset.card_le_card e).trans Finset.card_image_le
  intro t q
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (cap t q)
  exact ⟨i,rfl⟩

theorem short {l : List SlotCost} (e : k ≤ d)
    (v : ∀ t ∈ l, t.2 < κo k ∧ Short d t.2) :
    Short (d+2*l.length) (score k Prod.snd l) := by
  induction l with
  | nil => exact .zero _
  | cons t l ih =>
    have w := v t (List.mem_cons_self ..)
    have u := ih (fun t m => v t (List.mem_cons_of_mem _ m))
    rw [List.length_cons,show d+2*(l.length+1) = (d+2*l.length+1)+1 by omega]
    exact ((w.2.psi (.base w.1) e).more (by omega)).add (u.more (by omega))

def Small (L : Slots P I) (M : P.Pt → ℕ) (d : ℕ) :=
  L.pool.length ≤ d ∧ ∀ s t, t ∈ L.pool → Short (M s+d) t.2

theorem Small.one (h : Small L M d) (i : I) : Shown P M (L.cost i) d :=
  ⟨(L.valid _ (L.mem i)).2,fun s => h.2 s _ (L.mem i)⟩

theorem Small.score (h : Small L M d) : Shown P M L.value (3*d+j+1) := by
  refine ⟨L.ctrl,fun s => ?_⟩
  have u := h.1
  exact (short (k := j+1) (l := L.pool) (by omega : j+1 ≤ M s+d+j+1)
    (fun t m => ⟨(L.valid _ m).1,(h.2 s t m).more (by omega)⟩)).more (by omega)

theorem Small.bill {g r n : ℕ} (h : Small L M d) (v : g ≤ d) (w : r ≤ d) (z : n ≤ d) :
    Shown P M (L.costOf g r n) (3*d+j+10) := by
  refine ⟨L.named _ _ _,fun s => ?_⟩
  have u := (h.score.short s).more (show M s+(3*d+j+1) ≤ M s+(3*d+j+4) by omega)
  have l : Short (M s+(3*d+j+4)+2) (L.side n) :=
    u.join L.bound (by omega) ((Short.number n).more (by omega))
  have k : Short (M s+(3*d+j+4)+2+2) (L.rim r n) :=
    ((Short.number r).more (by omega)).join (num_below _ _) (by omega) l
  exact ((Short.number g).more (by omega : g ≤ M s+(3*d+j+4)+2+2)).join (num_below _ _) (by omega) k
end Pool

#print axioms Pool.clamp
#print axioms Pool.Small.bill

end
end SCG.Hardy
