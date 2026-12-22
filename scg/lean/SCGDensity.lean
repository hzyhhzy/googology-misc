import SCGContactField

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
namespace Density

variable {V : Type} {G : Graph V} {p q r s : Finset (Set V)}
  {a b c u v : Set V} {x y : V} {i j k : ℕ}

theorem high (h : k*s.card < score G s) :
    ∃ a ∈ s, k < (nbr G s a).card := by
  by_contra! no
  apply h.not_ge
  have a := sum_le_sum (s := s) no
  simpa [score,Nat.mul_comm] using a

theorem low (m : s.Nonempty) (h : score G s ≤ k*s.card) :
    ∃ a ∈ s, (nbr G s a).card ≤ k := by
  by_contra! no
  apply h.not_gt
  have a := sum_lt_sum_of_nonempty m no
  simpa [score,Nat.mul_comm] using a

def rate : ℕ → ℕ
  | 0 => 3
  | k+1 => 2*rate k+1

theorem shrink (f : Field G s) (m : a ∈ s) (v : b ∈ nbr G (s.erase a) a)
    (l : (nbr G (nbr G (s.erase a) a) b).card ≤ rate k)
    (h : rate (k+1)*s.card < score G s) :
    ∃ q : Finset (Set V), q.card < s.card ∧ Field G q ∧ rate (k+1)*q.card < score G q ∧
      (Found G q (k+2) → Found G s (k+2)) := by
  obtain ⟨y,t⟩ := mem.mp v
  let r := (s.erase a).erase b
  have e : b ≠ a := (mem_erase.mp y).1
  have ha : a ∉ r := by simp [r]
  have hb : b ∉ r := by simp [r]
  have u : a ∉ insert b r := by simp [ha,Ne.symm e]
  have z : insert b r = s.erase a := insert_erase y
  have p : insert a (insert b r) = s := by rw [z,insert_erase m]
  have w : Field G (insert a (insert b r)) := p.symm ▸ f
  obtain ⟨g,x⟩ := w.contract ha hb t
  have c := contract_count ha hb x e.symm (f.conn m) (f.conn (mem_erase.mp y).2) t
  have j : s.card = (insert (a ∪ b) r).card + 1 := by
    rw [←p,card_insert_of_notMem u,card_insert_of_notMem hb,card_insert_of_notMem x]
  rw [p,z] at c
  rw [c,j,Nat.mul_succ,rate] at h
  refine ⟨_,by omega,g,?_,fun d => p ▸ d.expand⟩
  rw [rate]
  omega

/-- The elementary contraction bound for excluded bipartite minors,
expressed directly for disjoint connected sets in an ambient graph. -/
theorem sparse (k : ℕ) (f : Field G s) (u : ¬Found G s (k+1)) :
    score G s ≤ rate k*s.card := by
  induction k generalizing s with
  | zero =>
    by_contra! h
    obtain ⟨a,w,j⟩ := high h
    have sub : nbr G s a ⊆ s := fun _ h => (mem.mp h).1
    apply u
    refine ⟨nbr G s a,{a},card_singleton _,singleton_subset_iff.mpr
      (mem.mpr ⟨w,self (f.conn w)⟩),j,f.sub sub,?_,?_⟩
    · intro b m x t
      exact ⟨_,sub m,t,Set.Subset.refl _⟩
    · intro b m c y
      rw [mem_singleton.mp m]
      exact (mem.mp y).2
  | succ k ih =>
    suffices ∀ n, ∀ (s : Finset (Set V)), s.card = n → Field G s →
        ¬Found G s (k+2) → score G s ≤ rate (k+1)*s.card from this _ _ rfl f u
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ind =>
      intro s e f u
      by_contra! h
      obtain ⟨a,m,l⟩ := high h
      have z : nbr G (s.erase a) a ⊆ s := fun _ w => (mem_erase.mp (mem.mp w).1).2
      have v : Field G (insert a (s.erase a)) := by rwa [insert_erase m]
      have b := ih (f.sub z) (fun r => u (by simpa only [insert_erase m] using Found.apex v (notMem_erase _ _) r))
      have p : (nbr G (s.erase a) a).Nonempty := by
        have v := nbr_insert G (notMem_erase a s) a
        rw [insert_erase m,ite_eq_left (self (f.conn m))] at v
        rw [rate] at l
        exact card_pos.mp (by omega)
      obtain ⟨c,r,d⟩ := low p b
      obtain ⟨q,y,t,x,a⟩ := shrink f m r d h
      exact x.not_ge (ind q.card (y.trans_eq e) q rfl t (fun z => u (a z)))

theorem three_pick (h : 3 ≤ p.card) :
    ∃ f : Slot → Set V, Function.Injective f ∧ ∀ i, f i ∈ p := by
  have t : 3 ≤ Fintype.card ↥p := by rwa [Fintype.card_coe]
  let f := fun i : Slot => (Fintype.equivFin ↥p).symm ⟨i.val,i.isLt.trans_le t⟩
  refine ⟨fun i => (f i).val,?_,fun i => (f i).property⟩
  intro i j e
  exact Fin.ext (congrArg (@Fin.val (Fintype.card ↥p)) ((Fintype.equivFin ↥p).symm.injective
    (show f i = f j from Subtype.ext e)))

theorem disc {L : List (Dart V)} [Fintype V] (d : G.Disc u L)
    (f : Field G s) (w : ∀ a ∈ s, a ⊆ u) : score G s ≤ 15*s.card := by
  refine sparse 2 f ?_
  rintro ⟨p,q,k,g,n,e,b,t⟩
  obtain ⟨l,il,ml⟩ := three_pick k.ge
  obtain ⟨r,ir,mr⟩ := three_pick (p := p \ q) (by rw [card_sdiff_of_subset g]; omega)
  have left (i : Slot) : l i ∈ p := g (ml i)
  have right (j : Slot) : r j ∈ p := (mem_sdiff.mp (mr j)).1
  have sep {i j : Slot} {x : V} (h : x ∈ l i) (y : x ∈ r j) : False :=
    (mem_sdiff.mp (mr j)).2 ((e.sep (left i) (right j) h y) ▸ (ml i))
  have sub (a : Set V) (y : a ∈ p) : a ⊆ u := by
    intro x z
    obtain ⟨_,k,v,_⟩ := b a y z
    exact w _ k v
  have adj (i j : Slot) : ∃ z : Dart V, z.1 ∈ l i ∧ (G.mate z).1 ∈ r j := by
    obtain ⟨x,h,y,o,v⟩ := t _ (ml i) _ (right j)
    rcases v with rfl|⟨u,x'⟩
    · exact (sep h o).elim
    exact ⟨(x,u),h,show (G.mate (x,u)).1 ∈ r j by rwa [x']⟩
  choose c src dst using adj
  let m : G.Patch u :=
    ⟨l,r,fun i => e.conn (left i),fun j => e.conn (right j),
      fun h k => il (e.sep (left _) (left _) h k),
      fun h k => ir (e.sep (right _) (right _) h k),fun h k => sep h k,
      fun i => sub _ (left i),fun j => sub _ (right j),c,src,dst⟩
  exact m.impossible d

#print axioms sparse
#print axioms disc

end Density
end
end SCG.Graph
