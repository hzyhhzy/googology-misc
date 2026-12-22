import SCGGap
/-! The first three indices, allowing arbitrary jumps in arguments. -/
namespace SCG.Three
noncomputable section
open F
open scoped Classical
variable {i j : Idx} {x y z a b t u : F}

abbrev d0 : Idx := ↑(0 : ℕ)
abbrev d1 : Idx := ↑(1 : ℕ)
abbrev d2 : Idx := ↑(2 : ℕ)
abbrev d3 : Idx := ↑(3 : ℕ)

theorem min (i : Idx) : d0 ≤ i := by
  cases i using WithTop.recTopCoe with
  | top => exact le_top
  | coe n => exact WithTop.coe_le_coe.mpr (Nat.zero_le _)

theorem low_cases (h : i ≤ d1) : i = d0 ∨ i = d1 := by
  rcases h.lt_or_eq with k|k
  · exact Or.inl ((idx_lt_succ_iff.mp k).antisymm (min _))
  exact Or.inr k

def Tiny : F → Prop
  | nil => True
  | node i a t => i ≤ d2 ∧ Tiny a ∧ Tiny t

def Fine (x : F) : Prop := OT x ∧ Tiny x
def Base (x : F) : Prop := Fine x ∧ AtMost d1 x

theorem Fine.left (n : Fine (node i a t)) : Fine a := ⟨n.1.args,n.2.2.1⟩
theorem Fine.right (n : Fine (node i a t)) : Fine t := ⟨n.1.rest,n.2.2.2⟩
theorem Fine.level (n : Fine (node i a t)) : i ≤ d2 := n.2.1
theorem Fine.base (n : Fine (node i a t)) (h : i ≠ d2) : Base (node i a t) :=
  ⟨n,n.1.atMost.mono (idx_lt_succ_iff.mp (n.level.lt_of_ne h))⟩

def rootIdx : F → Idx
  | nil => d0
  | node i _ _ => i

def Thin (x : F) : Prop := rootIdx x = d0

theorem Base.level (h : Base x) : rootIdx x ≤ d1 := by
  cases x with
  | nil => exact min _
  | node => exact h.2.1

theorem Base.not_two (h : Base (node i a t)) : i ≠ d2 :=
  (lt_of_le_of_lt h.level (by exact WithTop.coe_lt_coe.mpr (by decide : 1 < 2))).ne

theorem Base.same (g : Base x) (h : Base y) (e : Thin x ↔ Thin y) :
    rootIdx x = rootIdx y := by
  unfold Thin at e
  rcases low_cases g.level with m|m
  · exact m.trans (e.mp m).symm
  rcases low_cases h.level with l|l
  · exact (e.mpr l).trans l.symm
  exact m.trans l.symm

theorem Base.more (h : Base x) (m : ¬ Thin x) : rootIdx x = d1 :=
  (low_cases h.level).resolve_left m

theorem OT_seen (h : Seen i x (node i b u)) (n : OT x) : node i b u ≤ x := by
  induction x with
  | nil => cases h
  | node j a t ia it =>
    cases h with
    | root => exact le_rfl
    | next k => exact (it k n.rest).trans n.tail_lt.le
    | down l g =>
      rcases l.lt_or_eq with e|rfl
      · exact (lt_idx e).le
      exact (lt_arg (n.hd g.walk.hit)).le


theorem Tiny.of_hits (ny : OT y) (l : y < leaf 3)
    (hits : ∀ w, Hit d0 y w → w < leaf 3) : Tiny y := by
  induction y with
  | nil => trivial
  | node j c v ic iv =>
    exact ⟨idx_lt_succ_iff.mp (ny.lo_of_lt l).1,ic ny.args (hits _ (.root (min _)))
      (fun _ e => hits _ (.down (min _) e)),iv ny.rest (ny.tail_lt.trans l)
      (fun _ e => hits _ (.next e))⟩

abbrev endTerm : F := F.one d0 (leaf 3)
abbrev Small := {x : F // OT x ∧ x < endTerm}

theorem standard : OT endTerm := by
  refine norm_one.mpr ⟨?_,ot_leaf _⟩
  intro z g
  simp only [leaf,one,hit_node,not_hit_nil,or_false] at g
  exact g.2 ▸ nil_lt_node

theorem base_of_lt (n : OT x) (l : x < endTerm) : Base x ∧ Thin x := by
  induction x with
  | nil => exact ⟨⟨⟨n,trivial⟩,all_nil⟩,rfl⟩
  | node i a t _ ih =>
    obtain rfl : i = d0 := (idx_le l.le).antisymm (min i)
    have k := (node_lt_node.mp l).resolve_right (fun h => not_lt_nil h.2)
    have g := Tiny.of_hits n.args k (fun _ h => (n.hd h).trans k)
    exact ⟨⟨⟨n,min _,g,(ih n.rest (n.tail_lt.trans l)).1.1.2⟩,n.atMost.mono (min _)⟩,rfl⟩

#print axioms base_of_lt

end
end SCG.Three
