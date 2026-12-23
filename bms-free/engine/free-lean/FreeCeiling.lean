import FreeDemand
/-!
Canonical marked upper bound. Every target required at row s is
required at every positive row below s. Close the demands of each
row as a forest, independently of all other rows.
-/
namespace BM.Table.Free
set_option autoImplicit false
variable {h i j r s : Nat} {P Q : Table h} {f : Nat → Nat}
open Demand

def seed (P : Table h) (r : Nat) : Edges :=
  (List.range (P.n+1)).flatMap fun i =>
    (List.range (h+1)).filterMap fun s =>
      if r ≤ s ∧ 0 < P.p i s then some (i,P.p i s) else none

theorem seeded : (i,j) ∈ seed P r ↔
    i ≤ P.n ∧ ∃ s, s ≤ h ∧ r ≤ s ∧ 0 < P.p i s ∧ P.p i s = j := by
  simp only [seed,List.mem_flatMap,List.mem_range,List.mem_filterMap,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨a,ha,s,hs,e⟩
    split at e
    · rename_i t
      simp only [Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨ha,s,hs,t.1,t.2,rfl⟩
    contradiction
  rintro ⟨hi,s,hs,le,pos,rfl⟩
  exact ⟨i,hi,s,hs,by rw [if_pos ⟨le,pos⟩]⟩

theorem seed_order (P : Table h) (r : Nat) : Demand.Ordered (seed P r) P.n := by
  intro i j v
  obtain ⟨le,s,_,_,pos,rfl⟩ := seeded.mp v
  exact ⟨pos,P.lt_of_ne (Nat.ne_of_gt pos),le⟩

def upperCell (P : Table h) (i r : Nat) : Nat :=
  parent (close P.n (seed P r)) i

theorem upperCell_hit (p : 0 < upperCell P i r) :
    (i, upperCell P i r) ∈ close P.n (seed P r) := hit p

def ceiling (P : Table h) : Table h := build h P.n (upperCell P)

@[simp] theorem ceiling_n (P : Table h) : (ceiling P).n = P.n := rfl

theorem ceiling_p (P : Table h) (i : Nat) (hr : 0 < r) (rh : r ≤ h) :
    (ceiling P).p i r = upperCell P i r := by
  by_cases hi : 0 < i ∧ i ≤ P.n
  · exact build_p hi.2 hr rh (by unfold upperCell;have := small (close P.n (seed P r)) i;omega)
  have z : upperCell P i r = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro ne
    have := (seed_order P r).close P.n _ _ (upperCell_hit ne)
    omega
  rw [z]
  by_cases e : i = 0
  · rw [e,Table.zero]
  exact (ceiling P).outside (by rw [ceiling_n];omega) hr

theorem ceiling_holds (P : Table h) (hr : 0 < r) (rh : r ≤ h) :
    Holds (seed P r) (ceiling P) id r :=
  realizes (seed_order _ _) (fun i => ceiling_p P i hr rh)

theorem ceiling_emb (P : Table h) : Emb P (ceiling P) id := by
  refine ⟨rfl,Nat.le_refl _,fun a _ => a,?_⟩
  intro i hi r hr
  by_cases z : P.p i r = 0
  · rw [z];exact .zero _ _ _
  have rh := (P.bound hr z).2.1
  exact ceiling_holds P hr rh _ _ (seeded.mpr ⟨hi,r,rh,Nat.le_refl _,by omega,rfl⟩)

theorem ceiling_marked (P : Table h) : (ceiling P).Marked := by
  intro i _ r
  by_cases z : (ceiling P).p i (r+1) = 0
  · rw [z];exact .zero _ _ _
  have lt := (ceiling P).lt_of_ne z
  by_cases b : r = 0
  · subst r;rw [Table.base];exact .base _ (by omega)
  have rh := ((ceiling P).bound (by omega) z).2.1
  have v : Holds (seed P (r+1)) (ceiling P) id r := by
    intro a c e
    obtain ⟨le,s,hs,rs,pos,m⟩ := seeded.mp e
    exact ceiling_holds P (by omega : 0 < r) (by omega) _ _
      (seeded.mpr ⟨le,s,hs,by omega,pos,m⟩)
  apply Chain.next _ (Nat.ne_of_gt lt)
  rw [ceiling_p P i (by omega) rh] at z ⊢
  exact v.close (seed_order _ _) (fun a _ => a) P.n _ _ (upperCell_hit (Nat.pos_of_ne_zero z))

theorem ceiling_least (e : Emb P Q f) (mq : Q.Marked) : Emb (ceiling P) Q f := by
  refine ⟨e.zero,e.bound,e.mono,?_⟩
  intro i _ r hr
  by_cases z : (ceiling P).p i r = 0
  · rw [z,e.zero];exact .zero _ _ _
  have rh := ((ceiling P).bound hr z).2.1
  have v : Holds (seed P r) Q f r := by
    intro a c m
    obtain ⟨le,s,_,rs,_,rfl⟩ := seeded.mp m
    exact mq.mono (e.size le) (e.hit le s) rs
  rw [ceiling_p P i hr rh] at z ⊢
  exact v.close (seed_order _ _) e.mono P.n _ _ (upperCell_hit (Nat.pos_of_ne_zero z))

theorem ceiling_rank [Rank h] (P : Table h) : P ≼ʳ ceiling P :=
  (ceiling_emb P).rank (ceiling_marked P)

theorem ceiling_best [Rank h] (e : Emb P Q f) (mq : Q.Marked) : ceiling P ≼ʳ Q :=
  (ceiling_least e mq).rank mq

end BM.Table.Free

#print axioms BM.Table.Free.ceiling_rank
#print axioms BM.Table.Free.ceiling_best
