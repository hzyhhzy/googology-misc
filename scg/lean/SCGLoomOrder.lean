import SCGLoomPair

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
def coord (A : Loom I L) (p : A.Term) := ((A.stamp p.1).index p.2).val

theorem coord_wire (A : Loom I L) (l : L) (k : Fin (A.weight l)) :
    A.coord (A.wire l k) =
      2 * Scale.grid (A.budget (A.src l)) +
        (Scale.m (A.budget (A.src l)) * A.port l + k.val) := rfl

theorem coord_lt (eq : A.src l = A.src r) (h : A.port l < A.port r)
    {x y : A.Term} (u : x ∈ A.rows l) (v : y ∈ A.rows r) : A.coord x < A.coord y := by
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp u
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp v
  have p := a.isLt.trans_le (A.fits l)
  rw [coord_wire,coord_wire,eq]
  rw [eq] at p
  have t := Scale.large (A.budget (A.src r))
  have m := Nat.mul_le_mul_left (Scale.m (A.budget (A.src r))) h
  rw [Nat.mul_succ] at m
  omega

def Ordered (A : Loom I L) (i : I) (c : List L) :=
  (∀ l, l ∈ c ↔ A.src l = i) ∧ c.Pairwise (fun l r => A.port l < A.port r)

theorem ordered (A : Loom I L) [Fintype L] (i : I) : ∃ c, A.Ordered i c := by
  let U := {l // A.src l = i}
  let f := fun l : U => A.port l.val
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (A.unique (x.property.trans y.property.symm) h)
  letI := LinearOrder.lift' f inj
  refine ⟨(univ (α := U)).sort (· ≤ ·) |>.map Subtype.val,?_,?_⟩
  · intro l
    constructor
    · intro x
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp x
      exact r.property
    intro e
    exact List.mem_map.mpr ⟨⟨l,e⟩,by simp,rfl⟩
  exact List.pairwise_map.mpr (univ.sortedLT_sort.pairwise)

variable {c : List L}

theorem Ordered.nd (h : A.Ordered i c) : c.Nodup :=
  List.Pairwise.imp (fun w e => ne_of_lt w (congrArg A.port e)) h.2

theorem Ordered.all (h : A.Ordered i c) (e : A.special i = false) (x : A.T i) :
    (⟨i,x⟩ : A.Term) ∈ c.flatMap A.rows := by
  obtain ⟨z,m⟩ := A.bijective.2 ⟨i,x⟩
  rcases z with ⟨j,p⟩|⟨l,k⟩
  · obtain rfl : j = i := congrArg Sigma.fst m
    have t := p.1.isLt
    simp [Stamp.chords,Stamp.special,stamp,e] at t
  have u : A.wire l k = ⟨i,x⟩ := m
  exact List.mem_flatMap.mpr ⟨l,(h.1 _).mpr (congrArg Sigma.fst u),List.mem_ofFn.mpr ⟨k,u⟩⟩

theorem Ordered.sorted (h : A.Ordered i c) :
    (c.flatMap A.rows).Pairwise (fun x y => A.coord x < A.coord y) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro l _
    apply List.pairwise_ofFn.mpr
    intro x y t
    rw [coord_wire,coord_wire]
    omega
  exact List.Pairwise.imp_of_mem (fun x y k u hu v hv =>
    coord_lt (((h.1 _).mp x).trans ((h.1 _).mp y).symm) k hu hv) h.2

#print axioms Ordered.sorted
#print axioms Ordered.all

end Loom

end
end SCG.Graph
