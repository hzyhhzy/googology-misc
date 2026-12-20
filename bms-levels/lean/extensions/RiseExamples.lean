import RiseRecognize
/-! The example button has n columns and 2n-5 rows. Every possible
internal fork fires. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


def staircase : Nat → Nat → Spine
| d, 0 => .more d 0 (.tip (d+1) 1)
| d, k+1 => .more d 1 (staircase (d+1) k)

theorem heights (d k : Nat) : (staircase d k).depth = d := by
  cases k <;> rfl

theorem dimensions (d k : Nat) :
    (staircase d k).span = k+3 ∧ (staircase d k).mass = k+1 := by
  induction k generalizing d with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨n,m⟩ := ih (d+1)
    rw [staircase,Spine.span,Spine.mass,n,m];omega

theorem levels (hd : 0 < d) (hk : d+k+1 ≤ h) : (staircase d k).Legal h := by
  induction k generalizing d with
  | zero =>
    rw [staircase,Spine.Legal,Spine.Legal,Spine.depth];omega
  | succ k ih =>
    rw [staircase,Spine.Legal,heights]
    exact ⟨hd,by omega,ih (by omega) (by omega)⟩

theorem branches (hs : 2 ≤ s) (hp : 0 < p) (d k : Nat) :
    (staircase d k).forks s p = k+1 := by
  induction k generalizing d s p with
  | zero =>
    rw [staircase,Spine.forks,Spine.forks,if_pos (show branch s p 0 from .inr ⟨hs,hp⟩)]
  | succ k ih =>
    rw [staircase,Spine.forks,ih (by omega) Nat.one_pos,
      if_pos (show branch s p 1 from .inr ⟨hs,hp⟩)]

def examplePlan (n : Nat) : Plan :=
  if n = 4 then ⟨.more 2 1 (.tip 3 1),0⟩ else
    ⟨.more (n-2) 2 (staircase (n-1) (n-5)),0⟩

theorem example_spec {n : Nat} (hn : 4 ≤ n) :
    (examplePlan n).Valid (2*n-5) ∧ ((examplePlan n).source (2*n-5)).n = n ∧
    (examplePlan n).width = 3*2^(n-3) := by
  unfold examplePlan
  by_cases f : n=4
  · subst n;rw [if_pos rfl]
    simp [Plan.Valid,Plan.width,Spine.Legal,Spine.depth,Spine.mass,Spine.span,
      Spine.width,Spine.forks,branch]
  rw [if_neg f]
  have d := dimensions (n-1) (n-5)
  simp only [Plan.Valid,Plan.width,Plan.source_n,Spine.Legal,Spine.depth,Spine.mass,Spine.span,
    Spine.width,Spine.forks,d.1,d.2,
    if_pos (show branch 0 0 2 from .inl ⟨rfl,by omega⟩)]
  have he : n-2 < (staircase (n-1) (n-5)).depth := by rw [heights];omega
  refine ⟨⟨⟨by omega,he,levels (by omega) (by omega)⟩,by omega⟩,by omega,?_⟩
  rw [branches (by omega) (by omega),show n-5+1+1=n-3 by omega]

end BM.Table.Rise
