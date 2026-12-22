import SCGCopy

namespace SCG.Raw
open YesMetaZFC.BMS YesMetaZFC.BMS.ExpansionContext
variable {A B C W : Word} {c v : Col} {d p q i j k r m n z : ℕ}

def Deep (d : ℕ) (B : Word) := ∀ b ∈ B, d ≤ b.d

theorem Deep.mono (h : Deep d B) (l : i ≤ d) : Deep i B := fun _ u => l.trans (h _ u)
theorem Deep.cat (a : Deep d A) (b : Deep d B) : Deep d (A ++ B) := by
  intro c h
  exact (List.mem_append.mp h).elim (a c) (b c)
theorem Deep.cons (a : d ≤ c.d) (b : Deep d B) : Deep d (c :: B) := by
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact a
  exact b x h
@[simp] theorem deep_nil : Deep d [] := by simp [Deep]

/-- Only the depth ancestors of a hypothetical last column of depth z
need to have priority at least p. -/
def Ridge (p z : ℕ) (B : Word) : Prop :=
  ∀ i, i < B.length → (cell B i).d < z →
    (∀ j, i < j → j < B.length → (cell B i).d < (cell B j).d) →
    p ≤ (cell B i).q

theorem Ridge.cons (a : p ≤ c.q) (h : Ridge p z B) : Ridge p z (c :: B) := by
  intro i l m g
  cases i with
  | zero => exact a
  | succ i =>
    exact h i (Nat.lt_of_succ_lt_succ l) m
      (fun j f u => g (j+1) (Nat.succ_lt_succ f) (Nat.succ_lt_succ u))

theorem Ridge.pass (ha : Deep d A) (b : (B = [] ∧ z = d) ∨ (B ≠ [] ∧ (cell B 0).d = d))
    (h : Ridge p z B) : Ridge p z (A ++ B) := by
  intro i l m g
  rcases lt_or_ge i A.length with u|u
  · have v := ha _ (cell_mem u)
    rw [cell_app_left u] at m
    rcases b with ⟨rfl,rfl⟩|⟨b,e⟩
    · exact (v.not_gt m).elim
    have s : A.length < (A ++ B).length := by simp [List.length_pos_iff,b]
    have r := g _ u s
    rw [cell_app_left u,cell_app_right le_rfl,Nat.sub_self,e] at r
    exact (v.not_gt r).elim
  rw [List.length_append] at l
  rw [cell_app_right u] at m ⊢
  apply h _ (by omega) m
  intro j e w
  have r := g (A.length+j) (by omega) (by simp [w])
  rwa [cell_app_right u,cell_offset] at r

theorem site_mid_idx (l : A.length < j) (u : j < tip A B) :
    ∃ i, i < B.length ∧ j = A.length+(i+1) := by
  unfold tip at u
  exact ⟨j-A.length-1,by omega,by omega⟩

theorem root_ancestor (h : Deep (c.d+1) B) (l : c.d < v.d) :
    Anc (site A B c v) A.length (tip A B) := by
  refine (anc_iff tip_lt).mpr ⟨anchor_lt,?_⟩
  intro k a b
  rw [site_start]
  rcases b.lt_or_eq with e|rfl
  · exact h _ (site_mid_mem a e)
  rwa [site_end]

theorem root_above (h : Deep (c.d+1) B) (g : A.length < j) (u : j < tip A B) :
    Anc (site A B c v) A.length j := by
  refine (anc_iff (u.trans tip_lt)).mpr ⟨g,?_⟩
  intro k a b
  rw [site_start]
  exact h _ (site_mid_mem a (b.trans_lt u))

theorem raised_depth (h : Deep (c.d+1) B) (l : 0 < m) (i : ℕ)
    (u : i < (c :: B).length) :
    ascending (rows (site A B c v)) m A.length i 0 = true := by
  cases i with
  | zero => simp [ascending,l]
  | succ i =>
    have g : Anc (site A B c v) A.length (A.length+(i+1)) :=
      root_above h (by omega) (by simp [tip] at *; omega)
    simp only [ascending,decide_eq_true l,Bool.true_and,Bool.or_eq_true]
    exact .inr g

theorem level_from_ridge (h : Deep (c.d+1) B) (l : c.d < v.d) (g : c.q < v.q)
    (f : Ridge v.q v.d B) :
    parent 1 (rows (site A B c v)) (tip A B) = some A.length := by
  apply parent_level tip_lt (root_ancestor h l) (by rwa [site_start,site_end])
  intro k u w
  have m := (anc_iff tip_lt).mp w
  obtain ⟨i,a,rfl⟩ := site_mid_idx u m.1
  rw [site_end,site_mid a]
  apply f i a
  · have t := m.2 _ m.1 le_rfl
    rwa [site_mid a,site_end] at t
  intro j b r
  have v' := m.2 (A.length+(j+1)) (by omega) (by unfold tip; omega)
  rwa [site_mid a,site_mid r] at v'

theorem simple_level (h : Deep (c.d+1) B) (l : v.d = c.d+1) (g : c.q < v.q) :
    parent 1 (rows (site A B c v)) (tip A B) = some A.length := by
  apply level_from_ridge h (by omega) g
  intro i e m _
  have k := h _ (cell_mem e)
  omega

theorem active0 (h : Deep (c.d+1) B) :
    Active A B c ⟨c.d+1,0,0⟩ 0 := by
  refine ⟨parent_depth tip_lt anchor_lt ?_ ?_,by decide,?_⟩
  · rw [site_start,site_end]; exact Nat.lt_succ_self _
  · intro k l u
    rw [site_end]
    exact h _ (site_mid_mem l u)
  intro r l g
  apply parent_none tip_lt
  rw [site_end]
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl <;> rfl

theorem active1 (h : Deep (d+1) B) (l : d < z) (f : Ridge (p+1) z B) :
    Active A B ⟨d,p,0⟩ ⟨z,p+1,0⟩ 1 := by
  refine ⟨level_from_ridge h l (Nat.lt_succ_self p) f,by decide,?_⟩
  intro r a b
  obtain rfl : r = 2 := by omega
  apply parent_none tip_lt
  rw [site_end]
  rfl

theorem active2 (h : Deep (d+1) B) :
    Active A B ⟨d,p,0⟩ ⟨d+1,p+1,1⟩ 2 := by
  refine ⟨parent_flag tip_lt (simple_level h rfl (Nat.lt_succ_self p)) ?_,by decide,?_⟩
  · rw [site_start,site_end]
    exact Nat.zero_lt_one
  intro r a b
  omega

end SCG.Raw
