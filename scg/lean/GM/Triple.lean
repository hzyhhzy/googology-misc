import GM.Through
import SCGGraph

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

variable {m n : ℕ} {Ω : Type}

/-- A common countable edge namespace for all input patchworks. -/
def key (i : Option (Fin n)) : Option ℕ := i.map Fin.val

theorem key_inj : Function.Injective (key (n := n)) := by
  rintro (_|i) (_|j) h <;> simp [key] at *
  exact Fin.ext h

def locate (n : ℕ) (e : Option ℕ) : Option (Fin n) :=
  e.bind (fun i => if h : i < n then some ⟨i,h⟩ else none)

@[simp] theorem locate_key (i : Option (Fin n)) : locate n (key i) = i := by
  cases i with
  | none => rfl
  | some i => simp [locate,key]

/-- The three positions of every edge are distinct. The distinguished
edge is ordered too, and has its own label. -/
structure Triple (n : ℕ) (Ω : Type) where
  socket : Option (Fin n) → Slot → ℕ
  inj : ∀ i, Function.Injective (socket i)
  label : Option (Fin n) → Ω

namespace Triple

variable (T : Triple n Ω)

def joints : Set ℕ := {v | ∃ i k, T.socket i k = v}

def hyper : Hypergraph ℕ (Option ℕ) where
  vertexSet := T.joints
  edgeSet := Set.range (key (n := n))
  Inc e v := ∃ i k, key i = e ∧ T.socket i k = v
  vertex_mem_of_inc := by rintro e v ⟨i,k,_,h⟩;exact ⟨i,k,h⟩
  edge_mem_of_inc := by rintro e v ⟨i,_,h,_⟩;exact ⟨i,h⟩
  vertexSet_finite := by
    refine (Set.finite_range (fun z : Option (Fin n) × Slot => T.socket z.1 z.2)).subset ?_
    rintro _ ⟨i,k,rfl⟩
    exact ⟨(i,k),rfl⟩
  edgeSet_finite := Set.finite_range _

theorem at_key (i) (v) : T.hyper.Inc (key i) v ↔ ∃ k, T.socket i k = v := by
  constructor
  · rintro ⟨j,k,h,rfl⟩
    exact ⟨k,by rw [key_inj h]⟩
  rintro ⟨k,rfl⟩
  exact ⟨i,k,rfl,rfl⟩

def patch : Patchwork Ω ℕ (Option ℕ) where
  G := T.hyper.toRooted
  dom := T.hyper.edgeSet
  μ e := List.ofFn (T.socket (locate n e))
  Δ e := freePatch (T.hyper.ends e)
  φ e := T.label (locate n e)
  dom_subset := Set.Subset.rfl
  μ_nodup _ _ := List.nodup_ofFn.mpr (T.inj _)
  μ_set := by
    rintro _ ⟨i,rfl⟩
    ext v
    rw [locate_key]
    exact List.mem_ofFn.trans (T.at_key i v).symm
  Δ_verts _ _ := rfl
  Δ_free _ _ _ := freePatch_isFree _

theorem free (e) (_ : e ∈ T.patch.G.edgeSet) : (T.patch.Δ e).IsFree :=
  freePatch_isFree _

theorem edge (i : Option (Fin n)) : key i ∈ T.patch.G.edgeSet := ⟨i,rfl⟩

@[simp] theorem list_key (i : Option (Fin n)) : T.patch.μ (key i) = List.ofFn (T.socket i) :=
  congrArg (fun j => List.ofFn (T.socket j)) (locate_key i)

@[simp] theorem label_key (i : Option (Fin n)) : T.patch.φ (key i) = T.label i :=
  congrArg T.label (locate_key i)

theorem roots : T.patch.G.roots = [] := rfl

theorem skeleton {u v} :
    T.hyper.skeleton.Adj u v ↔ u ≠ v ∧ ∃ i k l, T.socket i k = u ∧ T.socket i l = v := by
  constructor
  · rintro ⟨d,e,⟨i,k,rfl,rfl⟩,h⟩
    obtain ⟨l,rfl⟩ := (T.at_key i v).mp h
    exact ⟨d,i,k,l,rfl,rfl⟩
  rintro ⟨d,i,k,l,rfl,rfl⟩
  exact ⟨d,key i,⟨i,k,rfl,rfl⟩,⟨i,l,rfl,rfl⟩⟩

#print axioms patch
#print axioms skeleton
end Triple

end
end SCG.GMT
