import HardyGM.DirectPad

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Graph
namespace Start

variable {V : Type} [Fintype V] {G : Graph V}
  {a b k m : ℕ} {t u : List SimpleCode}

structure Group (x : G.Simple) (k : ℕ) (P : ℕ → ℕ → Prop) (t : List SimpleCode) : Prop where
  good : Plain k t
  form : ∀ z ∈ t, ∃ a b, z = tag x a b ∧ P a b

theorem line (x : G.Simple) (reg : G.Full) (h : Fintype.card V+2*a+b ≤ k) :
    ∃ t, Group x k (fun i j => i = a ∧ j ≤ b) t ∧ t.length = b+1 := by
  induction b generalizing k with
  | zero =>
    refine ⟨[tag x a 0],⟨⟨by simp,⟨(tag_size x a 0).trans_le h,trivial⟩⟩,?_⟩,rfl⟩
    intro z g
    obtain rfl := List.mem_singleton.mp g
    exact ⟨_,_,rfl,rfl,le_refl _⟩
  | succ b ih =>
    obtain ⟨t,f,j⟩ := ih (k := k+1) (by omega)
    refine ⟨tag x a (b+1) :: t,⟨⟨List.pairwise_cons.mpr ⟨?_,f.good.bad⟩,
      ⟨(tag_size ..).trans_le h,f.good.fits⟩⟩,?_⟩,by simp [j]⟩
    · intro z g m
      obtain ⟨i,l,rfl,rfl,w⟩ := f.form z g
      have := tag_self x reg m
      omega
    intro z g
    rcases List.mem_cons.mp g with rfl|g
    · exact ⟨_,_,rfl,rfl,le_rfl⟩
    obtain ⟨i,l,rfl,rfl,w⟩ := f.form z g
    exact ⟨_,_,rfl,rfl,by omega⟩

theorem block_succ (x : G.Simple) (reg : G.Full) {P : ℕ → ℕ → Prop}
    (g : Group x k (fun i _ => i ≤ a) u) (f : Group x m (fun i j => i = a+1 ∧ P i j) t)
    (p : k ≤ m+t.length) : Group x m (fun i _ => i ≤ a+1) (t++u) := by
  refine ⟨f.good.append g.good p ?_,?_⟩
  · intro z hz w hw l
    obtain ⟨i,r,rfl,rfl,_⟩ := f.form _ hz
    obtain ⟨d,v,rfl,e⟩ := g.form _ hw
    have := tag_self x reg l
    omega
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨i,r,rfl,rfl,_⟩ := f.form _ h
    exact ⟨_,_,rfl,le_rfl⟩
  obtain ⟨i,r,rfl,q⟩ := g.form _ h
  exact ⟨_,_,rfl,by omega⟩

theorem block (x : G.Simple) (reg : G.Full) (h : Fintype.card V+2*a+b ≤ k) :
    ∃ t, Group x k (fun i _ => i ≤ a) t ∧ 2^a*(b+1) ≤ t.length := by
  induction a generalizing b k with
  | zero =>
    obtain ⟨t,f,j⟩ := line x reg h
    refine ⟨t,⟨f.good,?_⟩,by simp [j]⟩
    intro z g
    obtain ⟨_,_,rfl,rfl,_⟩ := f.form z g
    exact ⟨_,_,rfl,le_rfl⟩
  | succ a ih =>
    obtain ⟨t,f,j⟩ := line x reg h
    obtain ⟨u,g,r⟩ := ih (k := k+t.length) (b := 2*b+1) (by omega)
    refine ⟨t++u,block_succ x reg (P := fun _ v => v ≤ b) g f le_rfl,?_⟩
    rw [List.length_append,Nat.pow_succ,Nat.mul_assoc,show 2*(b+1) = 2*b+1+1 by omega]
    exact r.trans (Nat.le_add_left ..)


#print axioms block

end Start
end
end SCG.Hardy
