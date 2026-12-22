import GM.ThreeArms

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
def near (G : SCG.Graph V) (x : V) (A : Set V) := ∃ a ∈ A, G.Adj x a

def deep (G : SCG.Graph V) (r : V) := {x | x ≠ r ∧ ¬G.Adj r x}

omit [Fintype V] in
theorem near.mono (h : near G x A) (s : A ⊆ B) : near G x B := by
  obtain ⟨z,m,t⟩ := h
  exact ⟨_,s m,t⟩

omit [Fintype V] in
theorem near.insert (h : near G x A) (j : Joined G.Adj A) : Joined G.Adj (insert x A) := by
  obtain ⟨z,m,t⟩ := h
  exact (Joined.single _).union j sym ⟨x,rfl,z,m,Or.inr t⟩

omit [Fintype V] in
theorem far (m : A ⊆ deep G r) (a : G.Adj r x) : x ∉ A := fun h => (m h).2 a

omit [Fintype V] in
theorem away (m : A ⊆ deep G r) : r ∉ A := fun h => (m h).1 rfl

theorem last_step (g : Sound G) (d : B ⊆ deep G r) (l : Joined G.Adj B)
    (h : y ≠ v) (e : v ∉ B) (u : b ∈ B) (n : G.Adj r y) (p : near G y B) :
    Arm G v r b y (insert y B) :=
  ⟨fun z => z.elim h.symm e,fun z => z.elim (g.diff n) (away d),
    Or.inr ⟨Or.inr u,Or.inl rfl,p.insert l⟩⟩

theorem swing (g : Sound G) (a₁ : G.Adj v a)
    (b₁ : G.Adj r x) (b₂ : G.Adj r y) (b₃ : G.Adj r z)
    (m₁ : Arm G v r a x A) (q : B ⊆ deep G r) (s : C ⊆ deep G r)
    (w : Joined G.Adj B) (h : Joined G.Adj C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (yv : y ≠ v) (zv : z ≠ v) (ay : y ∉ A) (az : z ∉ A)
    (vb : v ∉ B) (vc : v ∉ C) (vB : near G v B) (vC : near G v C)
    (by₁ : near G y B) (bz : near G z B) (cy : near G y C) (cz : near G z C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    both G v r := by
  obtain ⟨b,u,a₂⟩ := vB
  obtain ⟨c,t,a₃⟩ := vC
  refine crossed g a₁ a₂ a₃ b₁ b₂ b₃ m₁
    (last_step g q w yv vb u b₂ by₁) (last_step g s h zv vc t b₃ cz)
    (last_step g q w zv vb u b₃ bz) (last_step g s h yv vc t b₂ cy)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ xy xz yz
  · exact disjoint_insert_right.mpr ⟨ay,ab⟩
  · exact disjoint_insert_right.mpr ⟨az,ac⟩
  · exact disjoint_insert_left.mpr ⟨fun e => e.elim yz (far s b₂),
      disjoint_insert_right.mpr ⟨far q b₃,bc⟩⟩
  · exact disjoint_insert_right.mpr ⟨az,ab⟩
  · exact disjoint_insert_right.mpr ⟨ay,ac⟩
  · exact disjoint_insert_left.mpr ⟨fun e => e.elim yz.symm (far s b₃),
      disjoint_insert_right.mpr ⟨far q b₂,bc⟩⟩
  · rintro rfl
    exact disjoint_left.mp ab (m₁.first (q u).1) u
  · rintro rfl
    exact disjoint_left.mp ac (m₁.first (s t).1) t
  exact fun e => disjoint_left.mp bc u (e.symm ▸ t)

#print axioms swing

end Cubic

end
end SCG.GMT
