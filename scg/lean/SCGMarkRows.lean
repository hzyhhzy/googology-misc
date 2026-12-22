import SCGCopyLow

namespace SCG
open YesMetaZFC.BMS
namespace Raw
variable {A B C : Word} {c v : Col} {d p i j k m n : ℕ}

/-- In a block of markers, every payload column has a low-priority
depth ancestor, possibly the column itself. -/
def Covered (d p : ℕ) (B : Word) :=
  ∀ i, i < B.length →
    (cell B i).d = d+1 ∧ (cell B i).q = p+1 ∨
    d+1 < (cell B i).d ∧ ∃ k, k ≤ i ∧ (cell B k).q ≤ p ∧
      ∀ j, k < j → j ≤ i → (cell B k).d < (cell B j).d

@[simp] theorem covered_nil : Covered d p [] := by simp [Covered]

theorem Covered.cat (a : Covered d p A) (b : Covered d p B) : Covered d p (A ++ B) := by
  intro i l
  rw [List.length_append] at l
  rcases lt_or_ge i A.length with u|u
  · rw [cell_app_left u]
    rcases a i u with g|⟨g,k,m,h,r⟩
    · exact .inl g
    refine .inr ⟨g,k,m,?_,?_⟩
    · rwa [cell_app_left (m.trans_lt u)]
    intro j h' t
    rw [cell_app_left (m.trans_lt u),cell_app_left (t.trans_lt u)]
    exact r j h' t
  rw [cell_app_right u]
  rcases b (i-A.length) (by omega) with g|⟨g,k,m,h,r⟩
  · exact .inl g
  refine .inr ⟨g,A.length+k,by omega,?_,?_⟩
  · rwa [cell_offset]
  intro j h' t
  rw [cell_offset,cell_app_right (by omega)]
  exact r _ (by omega) (by omega)

theorem cover_marker : Covered d p [⟨d+1,p+1,1⟩] := by
  intro i l
  obtain rfl : i = 0 := by simpa using l
  exact .inl ⟨rfl,rfl⟩

theorem cover_tree (h : Deep (d+2+1) B) (g : i ≤ p) :
    Covered d p (⟨d+2,i,0⟩ :: B) := by
  intro k l
  refine .inr ⟨?_,0,Nat.zero_le _,g,?_⟩
  · cases k with
    | zero => exact Nat.lt_succ_self _
    | succ k => exact Nat.lt_trans (Nat.lt_succ_self _) (h _ (cell_mem (Nat.lt_of_succ_lt_succ l)))
  intro j hj u
  cases j with
  | zero => contradiction
  | succ j => exact h _ (cell_mem (Nat.lt_of_succ_lt_succ (u.trans_lt l)))

abbrev anchor (d p : ℕ) : Col := ⟨d,p,0⟩
abbrev finalMark (d p : ℕ) : Col := ⟨d+1,p+1,1⟩

theorem active_mark_iff (h : Deep (d+1) B) (u : Covered d p B)
    (A : Word) (i : ℕ) (e : i < B.length) :
    raiseQ A B (anchor d p) (finalMark d p) 2 (i+1) ↔ (cell B i).d = d+1 := by
  let W := site A B (anchor d p) (finalMark d p)
  let j := A.length+(i+1)
  have l : j < tip A B := by simp [j,tip,e]
  have v : j < W.length := l.trans tip_lt
  have st : cell W A.length = anchor d p := site_start
  have ed : cell W j = cell B i := site_mid e
  have f : raiseQ A B (anchor d p) (finalMark d p) 2 (i+1) ↔ AncQ W A.length j := by
    simp [raiseQ,ascending,AncQ,W,j]
  rw [f]
  rcases u i e with ⟨r,q⟩|⟨r,k,t,g,y⟩
  · refine iff_of_true ?_ r
    have par : parent 0 (rows W) j = some A.length := by
      apply parent_depth v (by dsimp [j]; omega)
      · rw [st,ed,r]
        exact Nat.lt_succ_self _
      intro a g b
      rw [ed,r]
      exact h _ (site_mid_mem g (b.trans l))
    apply direct_parent_isAncestor
    refine parent_level v (direct_parent_isAncestor par) ?_ ?_
    · rw [st,ed,q]; exact Nat.lt_succ_self _
    intro a g b
    exact (g.not_ge (ancestor_le_parent par b)).elim
  refine iff_of_false ?_ r.ne'
  intro anc
  rcases t.lt_or_eq with b|rfl
  · have mid : Anc W (A.length+(k+1)) j := by
      apply (anc_iff v).mpr
      refine ⟨by dsimp [j]; omega,?_⟩
      intro a b' l'
      have r0 := site_mid_idx (show A.length < a by omega) (l'.trans_lt l)
      obtain ⟨z,hz,rfl⟩ := r0
      rw [show cell W (A.length+(k+1)) = cell B k from site_mid (b.trans e),
        show cell W (A.length+(z+1)) = cell B z from site_mid hz]
      exact y z (by omega) (by dsimp [j] at l'; omega)
    have b' := ancq_between anc v mid (by omega)
    rw [st,show cell W (A.length+(k+1)) = cell B k from site_mid (b.trans e)] at b'
    exact b'.not_ge g
  have b' := ancq_lt anc v
  rw [st,ed] at b'
  exact b'.not_ge g

def move (d n : ℕ) (c : Col) : Col :=
  ⟨c.d+n, if c.d ≤ d+1 then c.q+n else c.q,c.t⟩

theorem copy_mark (h : Deep (d+1) B) (u : Covered d p B)
    (A : Word) (n : ℕ) :
    copyBlock (rows (site A B (anchor d p) (finalMark d p))) (rows (anchor d p :: B))
      2 A.length n (finalMark d p).vec =
        rows ((anchor d p :: B).map (move d n)) := by
  rw [copy_alter (by decide) (raised_depth h (by decide))]
  apply congrArg rows
  have x : (finalMark d p).d - (anchor d p).d = 1 := Nat.add_sub_cancel_left _ _
  have y : (finalMark d p).q - (anchor d p).q = 1 := Nat.add_sub_cancel_left _ _
  rw [List.mapIdx_eq_iff]
  intro i
  rw [List.getElem?_map]
  cases i with
  | zero =>
    have r : raiseQ A B (anchor d p) (finalMark d p) 2 0 := by simp [raiseQ,ascending]
    simp only [List.getElem?_cons_zero,Option.map_some,alter,move,r,x,y,Nat.mul_one,↓reduceIte]
    rw [if_pos (Nat.le_succ d)]
  | succ i =>
    rw [List.getElem?_cons_succ]
    by_cases g : i < B.length
    · have m := h _ (cell_mem g)
      have r : raiseQ A B (anchor d p) (finalMark d p) 2 (i+1) ↔ B[i].d ≤ d+1 := by
        rw [active_mark_iff h u A i g,cell_eq g]
        rw [cell_eq g] at m
        omega
      simp only [List.getElem?_eq_getElem g,Option.map_some,alter,move,x,y,Nat.mul_one,r]
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem expand_mark (h : Deep (d+1) B) (u : Covered d p B) (A : Word) (n : ℕ) :
    expand (pack (site A B (anchor d p) (finalMark d p))) n =
      pack (A ++ (List.range (n+1)).flatMap fun k => (anchor d p :: B).map (move d k)) :=
  (active2 h).parts n _ (copy_mark h u A)

end Raw
end SCG
