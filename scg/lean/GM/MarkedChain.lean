import GM.MarkedPoint

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

def walk (𝓕 : Set (Form α β)) : ℕ → Set (Form α β)
  | 0 => {W | ∃ B ∈ 𝓕, B.marks = W.marks ∧ IsCompletionOf B.base W.base}
  | n+1 => extend (walk 𝓕 n)

def chains (𝓕 : Set (Form α β)) (n : ℕ) := {W : Form α β |
  ∃ B ∈ 𝓕, B.marks = W.marks ∧ W.base ∈ chainSet {B.base} n}

theorem Rated.walk (h : Rated 𝓕) (n : ℕ) : Rated (Marked.walk 𝓕 n) := by
  induction n with
  | zero =>
    apply h.transfer 0
    rintro W ⟨B,m,y,v⟩
    exact ⟨B,m,v,y ▸ Leaves.refl _⟩
  | succ n ih => exact ih.extend

theorem Rated.chains (h : Rated 𝓕) (n : ℕ) : Rated (Marked.chains 𝓕 n) := by
  apply (Rated.iUnion_lt (F := Marked.walk 𝓕) (n+1) (fun i _ => h.walk i)).transfer 0
  rintro W ⟨B,m,p,Q,⟨s,k,l,⟨_,rfl,r⟩,rfl,y⟩,d⟩
  have e : ∀ i ≤ k, ∃ U ∈ Marked.walk 𝓕 i, U.base = s i ∧ U.marks = B.marks := by
    intro i hi
    induction i with
    | zero =>
      have t : B.marks ⊆ (s 0).G.edgeSet := by rw [r.G_eq]; exact B.subset
      exact ⟨⟨s 0,B.marks,t⟩,⟨B,m,rfl,r⟩,rfl,rfl⟩
    | succ i ih =>
      obtain ⟨U,b,x,v⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨f,w,a⟩ := y i hi
      have t : U.marks ⊆ (s (i+1)).G.edgeSet := by rw [a.edgeSet_eq,← x]; exact U.subset
      exact ⟨⟨s (i+1),U.marks,t⟩,⟨U,b,rfl,f,w,show IsOneVertexExtension U.base _ _ _ from x ▸ a⟩,rfl,v⟩
  obtain ⟨U,g,t,o⟩ := e k le_rfl
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨U,⟨k,Nat.lt_succ_of_le l,g⟩,?_,?_⟩
  · rw [t]
    exact d
  rw [o,p]
  exact Leaves.refl _

#print axioms Rated.chains

end Marked

end Halls

end
end SCG.GMT
