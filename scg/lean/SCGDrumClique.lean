import SCGContract
import SCGGrid
import SCGPalette

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Drum

theorem next_of_val {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) : next i = j := by
  apply Fin.ext
  simp [next,h]

theorem along_ring {n : ℕ} {i j : Fin n} (σ : Equiv.Perm (Fin n)) (b : Bool)
    (h : Consecutive i.val j.val) : (graph σ).Adj (i,b) (j,b) := by
  rcases h with k|k
  · exact ⟨0,by simp [next_of_val k]⟩
  exact Adj.symm ⟨0,by simp [next_of_val k]⟩

namespace Palette
variable {A : Type} (D : Palette A) (a : A)

theorem fit (i : Fin D.M) : i.val < D.cols a := by unfold cols; omega

def block (i j : Fin D.M) : Fin D.n :=
  ⟨2 * D.mid a + 1 + (D.cols a * i.val + j.val),by
    have l := Layout.block_lt i.isLt (D.fit a j)
    have e := (D.layout a).len
    omega⟩

def row (i j : Fin D.M) : D.Space a := (D.block a i j,false)
def col (j i : Fin D.M) : D.Space a := ((D.layout a).perm (D.block a i j),true)

theorem join (i j : Fin D.M) : (D.control a).Adj (D.row a i j) (D.col a j i) := ⟨2,rfl⟩

theorem row_val (i j : Fin D.M) :
    (D.row a i j).1.val = 2*D.mid a+1+(D.cols a*i.val+j.val) := rfl

theorem col_val (j i : Fin D.M) :
    (D.col a j i).1.val + (D.M*j.val+i.val) = D.n-1 :=
  (D.layout a).perm_at i.isLt (D.fit a j) rfl

theorem row_link (i : Fin D.M) : Joined (D.control a).Adj (Set.range (D.row a i)) := by
  rw [← Set.image_univ]
  refine (line_connected i).image _ ?_
  intro j _ l _ e
  refine Or.inr (along_ring _ false ?_)
  change Consecutive (D.row a i j).1.val (D.row a i l).1.val
  rw [D.row_val,D.row_val]
  unfold Consecutive at *
  omega

theorem col_link (j : Fin D.M) : Joined (D.control a).Adj (Set.range (D.col a j)) := by
  rw [← Set.image_univ]
  refine (line_connected j).image _ ?_
  intro i _ l _ e
  refine Or.inr (along_ring _ true ?_)
  change Consecutive (D.col a j i).1.val (D.col a j l).1.val
  have p := D.col_val a j i
  have q := D.col_val a j l
  unfold Consecutive at *
  omega

theorem touch (i j : Fin D.M) :
    Touches (D.control a).Adj (Set.range (D.row a i)) (Set.range (D.col a j)) :=
  ⟨_,⟨j,rfl⟩,_,⟨i,rfl⟩,Or.inr (D.join a i j)⟩

theorem block_same {i j k l : Fin D.M} (e : D.block a i j = D.block a k l) :
    i = k ∧ j = l := by
  have g := Layout.block_inj (D.fit a j) (D.fit a l) (x := i.val) (z := k.val)
    (Nat.add_left_cancel (show 2 * D.mid a + 1 + _ = 2 * D.mid a + 1 + _ from congrArg Fin.val e))
  exact ⟨Fin.ext g.1, Fin.ext g.2⟩

def clique : Minor (Clique (Fin D.M)) (D.control a).Adj where
  part i := Set.range (D.row a i) ∪ Set.range (D.col a i)
  connected i := (D.row_link a i).union (D.col_link a i) (fun _ _ => Adj.symm) (D.touch a i i)
  apart := by
    rintro i k w (⟨j,rfl⟩|⟨j,rfl⟩) (⟨l,e⟩|⟨l,e⟩)
    · exact (D.block_same a (congrArg Prod.fst e.symm)).1
    · cases congrArg Prod.snd e
    · cases congrArg Prod.snd e
    exact (D.block_same a ((D.layout a).perm.injective (congrArg Prod.fst e.symm))).2
  edge i j _ := (D.touch a i j).mono Set.subset_union_left Set.subset_union_right

theorem clash [Fintype W] (e : (D.control a).Top H) :
    Nonempty (Minor (Clique (Fin D.M)) H.Adj) := by
  obtain ⟨_,⟨r⟩⟩ := e
  exact ⟨(D.clique a).comp r.contract⟩

#print axioms clash
end Palette
end Drum

end
end SCG.Graph
