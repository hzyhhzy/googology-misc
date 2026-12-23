import FreeForkSeed
/-! Two short counterexamples in the descendants of the second term. -/
namespace BM.Table.Free.Fork.Examples
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

def cut (P Q : Table 3) (k : Nat) : Prop :=
  0 < P.n ∧ Q.n ≤ (P.expand k).n ∧
  ∀ i ∈ List.range (Q.n+1), ∀ r ∈ List.range 4, Q.p i r = (P.expand k).p i r

instance (P Q : Table 3) (k : Nat) : Decidable (cut P Q k) := by
  unfold cut
  infer_instance

theorem cut.desc {P Q : Table 3} {k : Nat} (z : cut P Q k) : Desc P Q := by
  obtain ⟨hp,hn,eq⟩ := z
  have h : Pre Q (P.expand k) := by
    refine ⟨hn,?_⟩
    intro i hi r
    by_cases b : r < 4
    · exact eq i (List.mem_range.mpr (by omega)) r (List.mem_range.mpr b)
    rw [Q.above (by omega : 3 < r),(P.expand k).above (by omega : 3 < r)]
  exact .cons ⟨hp,k,rfl⟩ h.desc

def mix1 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1]]
def mix2 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,4,0]]
def mix3 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,3,3]]
def mix4 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,3,0]]
def mix5 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,2,0]]
def mix6 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,1,1],[5,5,0]]
def mix7 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,1,1],[5,1,1]]
def mix8 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,1,1],[5,1,0]]
def mix9 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,1,1],[5,0,0]]
def mix10 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,1,1],[4,1,1]]
def mix11 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,1,1],[4,1,0]]
def mix : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,0],[0,3,3],[4,1,1],[4,0,0]]

theorem mix_desc : Desc (seed.expand 2) mix := by
  have h0 : cut (seed.expand 2) mix1 0 := by decide
  have h1 : cut mix1 mix2 2 := by decide
  have h2 : cut mix2 mix3 1 := by decide
  have h3 : cut mix3 mix4 1 := by decide
  have h4 : cut mix4 mix5 1 := by decide
  have h5 : cut mix5 mix6 1 := by decide
  have h6 : cut mix6 mix7 1 := by decide
  have h7 : cut mix7 mix8 1 := by decide
  have h8 : cut mix8 mix9 1 := by decide
  have h9 : cut mix9 mix10 1 := by decide
  have h10 : cut mix10 mix11 1 := by decide
  have h11 : cut mix11 mix 1 := by decide
  exact (((((((((((h0.desc.trans h1.desc).trans h2.desc).trans h3.desc).trans h4.desc).trans h5.desc).trans h6.desc).trans h7.desc).trans h8.desc).trans h9.desc).trans h10.desc).trans h11.desc)

def cross1 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,3,0]]
def cross2 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,2,1]]
def cross3 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,2,0]]
def cross4 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[4,4,1]]
def cross5 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[4,4,0]]
def cross6 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[4,1,1]]
def cross7 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[4,1,0]]
def cross8 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[4,0,0]]
def cross9 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[3,1,1]]
def cross10 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[3,1,0]]
def cross11 : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[3,0,0]]
def cross : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,1],[3,1,1],[2,2,1]]

theorem cross_desc : Desc (seed.expand 2) cross := by
  have h0 : cut (seed.expand 2) cross1 1 := by decide
  have h1 : cut cross1 cross2 1 := by decide
  have h2 : cut cross2 cross3 1 := by decide
  have h3 : cut cross3 cross4 1 := by decide
  have h4 : cut cross4 cross5 1 := by decide
  have h5 : cut cross5 cross6 1 := by decide
  have h6 : cut cross6 cross7 1 := by decide
  have h7 : cut cross7 cross8 1 := by decide
  have h8 : cut cross8 cross9 1 := by decide
  have h9 : cut cross9 cross10 1 := by decide
  have h10 : cut cross10 cross11 1 := by decide
  have h11 : cut cross11 cross 1 := by decide
  exact (((((((((((h0.desc.trans h1.desc).trans h2.desc).trans h3.desc).trans h4.desc).trans h5.desc).trans h6.desc).trans h7.desc).trans h8.desc).trans h9.desc).trans h10.desc).trans h11.desc)

/-- A low cut at 4 includes columns with distinct third parents. -/
theorem mixed : ∃ P, Desc (seed.expand 2) P ∧ P.n = 6 ∧ P.top = 1 ∧ P.root = 4 ∧
    P.p 4 3 = 3 ∧ P.p 5 3 = 1 ∧
    (P.expand 1).p 6 3 = 3 ∧ (P.expand 1).p 7 3 = 1 :=
  ⟨mix,mix_desc,by decide⟩

/-- The middle edge 5 to 2 passes 4, which points to 1. -/
theorem crossing : ∃ P, Desc (seed.expand 2) P ∧ P.n = 5 ∧
    P.p 5 2 = 2 ∧ P.p 4 2 = 1 :=
  ⟨cross,cross_desc,by decide⟩

#print axioms mixed
#print axioms crossing
end BM.Table.Free.Fork.Examples
