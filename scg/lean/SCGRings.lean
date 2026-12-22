import SCGPatternMap

/-! Two cycles joined by a perfect matching. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}

def Adj (G : Graph V) (v w : V) : Prop := ∃ i, (G.mate (v,i)).1 = w

theorem Adj.symm {v w : V} (a : G.Adj v w) : G.Adj w v := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨(G.mate (v,i)).2,by rw [Prod.eta,flip_flip]⟩

theorem Routing.adj_iff (a : Routing G H f) (s : Function.Surjective f)
    (g : G.Full) (v w : V) : H.Adj (f v) (f w) ↔ G.Adj v w := by
  have follow {u z : V} {i j : Slot} (l : a.arc (f u,i) (z,j)) :
      f (G.mate (z,j)).1 = (H.mate (f u,i)).1 := by
    have rev := a.reverse l
    obtain ⟨b,d⟩ := s (H.mate (f u,i)).1
    have u' : a.arc (f b,(H.mate (f u,i)).2) (G.mate (z,j)) := by
      rwa [d,Prod.eta]
    rw [((a.branch _ _).mp ⟨_,u'⟩).1,d]
  choose k hk using fun j => (a.branch v (v,j)).mpr ⟨rfl,g.used _⟩
  have inj : Function.Injective k := by
    intro i j e
    have d := hk i
    rw [e] at d
    exact congrArg Prod.snd (a.unique d (hk j))
  constructor
  · rintro ⟨i,u⟩
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    exact ⟨j,a.inj ((follow (hk j)).trans u)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨k i,(follow (hk i)).symm⟩

namespace Drum
variable {n : ℕ}
abbrev Pt (n : ℕ) := Fin n × Bool

def next (i : Fin n) : Fin n :=
  ⟨if i.val+1 < n then i.val+1 else 0,by split <;> omega⟩
def prev (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩

@[simp] theorem prev_next (i : Fin n) : prev (next i) = i := by
  apply Fin.ext
  by_cases e : i.val+1 < n <;> simp [prev,next,e]
  omega
@[simp] theorem next_prev (i : Fin n) : next (prev i) = i := by
  apply Fin.ext
  simp only [next,prev]
  split_ifs <;> omega
theorem next_ne (l : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  simp only [Fin.ext_iff,next,ne_eq]
  split_ifs <;> omega
theorem prev_ne (l : 2 ≤ n) (i : Fin n) : prev i ≠ i :=
  fun e => next_ne l (prev i) (by rw [next_prev,e])

def Near (i j : Fin n) := next i = j ∨ prev i = j
theorem Near.symm {i j : Fin n} (h : Near i j) : Near j i := by
  rcases h with rfl|rfl
  · exact .inr (prev_next _)
  exact .inl (next_prev _)

variable (σ : Equiv.Perm (Fin n))

def xport (b : Bool) : Equiv.Perm (Fin n) := if b then σ.symm else σ

@[simp] theorem xport_flip (b : Bool) (i : Fin n) :
    xport σ (!b) (xport σ b i) = i := by cases b <;> simp [xport]

def mate : Dart (Pt n) → Dart (Pt n)
  | ((i,b),k) => if k = 0 then ((next i,b),1) else
    if k = 1 then ((prev i,b),0) else ((xport σ b i,!b),2)

def graph : Graph (Pt n) where
  mate := mate σ
  flip := by
    rintro ⟨⟨i,b⟩,k⟩
    rcases slot_cases k with rfl|rfl|rfl
    all_goals simp [mate]

@[simp] theorem edge0 (i : Fin n) (b : Bool) :
    (graph σ).mate ((i,b),0) = ((next i,b),1) := rfl
@[simp] theorem edge1 (i : Fin n) (b : Bool) :
    (graph σ).mate ((i,b),1) = ((prev i,b),0) := rfl
@[simp] theorem edge2 (i : Fin n) (b : Bool) :
    (graph σ).mate ((i,b),2) = ((xport σ b i,!b),2) := rfl

theorem full (l : 2 ≤ n) : (graph σ).Full := by
  rintro ⟨⟨i,b⟩,k⟩
  rcases slot_cases k with rfl|rfl|rfl <;> simp [next_ne l,prev_ne l]

theorem adj (i j : Fin n) (b c : Bool) :
    (graph σ).Adj (i,b) (j,c) ↔
    (Near i j ∧ b = c) ∨ (xport σ b i = j ∧ (!b) = c) := by
  constructor
  · rintro ⟨k,e⟩
    rcases slot_cases k with rfl|rfl|rfl <;> simp at e
    · exact .inl ⟨.inl e.1,e.2⟩
    · exact .inl ⟨.inr e.1,e.2⟩
    · exact .inr ⟨e.1, by simp [e.2]⟩
  · rintro (⟨h|h,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
    · exact ⟨2,rfl⟩

end Drum
end
end SCG.Graph
