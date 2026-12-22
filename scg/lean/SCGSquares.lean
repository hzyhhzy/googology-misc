import SCGRingCut

/-! Short cycles and their depth are intrinsic invariants. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}

def Square (G : Graph V) (v : V) : Prop :=
  ∃ z a b, v ≠ z ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj z a ∧ G.Adj z b

def Depth (G : Graph V) : ℕ → V → Prop
  | 0, x => G.Square x
  | k+1, x => G.Depth k x ∧ ∀ y, G.Adj x y → G.Depth k y

theorem Square.map {x} (h : G.Square x) (f : V → W)
    (u : Function.Injective f) (k : ∀ v w, G.Adj v w → H.Adj (f v) (f w)) :
    H.Square (f x) := by
  obtain ⟨z,a,b,ne,d,m,n,p,q⟩ := h
  exact ⟨_,_,_,u.ne ne,u.ne d,k _ _ m,k _ _ n,k _ _ p,k _ _ q⟩

theorem square_iff {f : V → W} (u : Function.Bijective f)
    (k : ∀ v w, H.Adj (f v) (f w) ↔ G.Adj v w) (x : V) :
    H.Square (f x) ↔ G.Square x := by
  refine ⟨?_,fun h => h.map f u.1 (fun _ _ => (k _ _).mpr)⟩
  rintro ⟨z,a,b,ne,d,m,n,p,q⟩
  obtain ⟨z,rfl⟩ := u.2 z
  obtain ⟨a,rfl⟩ := u.2 a
  obtain ⟨b,rfl⟩ := u.2 b
  exact ⟨z,a,b,fun e => ne (congrArg f e),fun e => d (congrArg f e),
    (k _ _).mp m,(k _ _).mp n,(k _ _).mp p,(k _ _).mp q⟩

theorem Routing.depth (a : Routing G H f) (u : Function.Surjective f) (g : G.Full)
    (k : ℕ) (x : V) : H.Depth k (f x) ↔ G.Depth k x := by
  induction k generalizing x with
  | zero => exact square_iff ⟨a.inj,u⟩ (a.adj_iff u g) x
  | succ k ih =>
    rw [Depth,Depth,ih]
    apply and_congr_right
    intro _
    constructor
    · exact fun h y b => (ih y).mp (h _ ((a.adj_iff u g _ _).mpr b))
    intro h y b
    obtain ⟨z,rfl⟩ := u y
    exact (ih z).mpr (h z ((a.adj_iff u g _ _).mp b))

namespace Drum
variable {n : ℕ} {i j k m : Fin n} {b c : Bool} {σ : Equiv.Perm (Fin n)}

theorem near_eq (i j : Fin n) : Near i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    i.val+1 = n ∧ j.val = 0 ∨ j.val+1 = n ∧ i.val = 0 := by
  simp only [Near,Fin.ext_iff,next,prev]
  split_ifs <;> omega

theorem near_ne (hn : 2 ≤ n) (h : Near i j) : i ≠ j := by
  intro e
  subst j
  exact h.elim (next_ne hn i) (prev_ne hn i)

theorem same_paths (h : 5 ≤ n) (ne : i ≠ j)
    (a : Near i k) (b : Near i m) (c : Near j k) (d : Near j m) : k = m := by
  simp only [near_eq,Fin.ext_iff,ne_eq] at *
  omega

@[simp] theorem adj_same (σ : Equiv.Perm (Fin n)) (i j : Fin n) (b : Bool) :
    (graph σ).Adj (i,b) (j,b) ↔ Near i j := by simp [adj]

@[simp] theorem adj_flip (σ : Equiv.Perm (Fin n)) (i j : Fin n) (b : Bool) :
    (graph σ).Adj (i,b) (j,!b) ↔ xport σ b i = j := by cases b <;> simp [adj]

theorem bool_pair (b c : Bool) : c = b ∨ c = !b := by cases b <;> cases c <;> simp

theorem common_same {y : Pt n} (ne : i ≠ j)
    (u : (graph σ).Adj (i,b) y) (v : (graph σ).Adj (j,b) y) :
    Near i y.1 ∧ Near j y.1 ∧ y.2 = b := by
  obtain ⟨k,c⟩ := y
  rcases bool_pair b c with e|e <;> subst c
  · exact ⟨(adj_same ..).mp u,(adj_same ..).mp v,rfl⟩
  simp only [adj_flip] at u v
  exact (ne ((xport σ b).injective (u.trans v.symm))).elim

theorem common_flip {y : Pt n}
    (u : (graph σ).Adj (i,b) y) (v : (graph σ).Adj (j,!b) y) :
    y = (xport σ (!b) j,b) ∧ Near i (xport σ (!b) j) ∨
    y = (xport σ b i,!b) ∧ Near (xport σ b i) j := by
  obtain ⟨k,c⟩ := y
  rcases bool_pair b c with e|e <;> subst c
  · have m : xport σ (!b) j = k := by
      apply (adj_flip σ j k (!b)).mp
      simpa only [Bool.not_not] using v
    subst k
    exact .inl ⟨rfl,(adj_same ..).mp u⟩
  obtain rfl := (adj_flip ..).mp u
  exact .inr ⟨rfl,((adj_same ..).mp v).symm⟩

theorem square (hn : 5 ≤ n) :
    (graph σ).Square (i,b) ↔ ∃ j, Near i j ∧ Near (xport σ b i) (xport σ b j) := by
  constructor
  · rintro ⟨⟨j,c⟩,a,d,e,ne,x,y,u,v⟩
    rcases bool_pair b c with eq|eq <;> subst c
    · have g : i ≠ j := fun l => e (by rw [l])
      obtain ⟨ai,aj,ab⟩ := common_same g x u
      obtain ⟨di,dj,db⟩ := common_same g y v
      exact (ne (Prod.ext (same_paths hn g ai di aj dj) (ab.trans db.symm))).elim
    refine ⟨xport σ (!b) j,?_⟩
    simp only [show xport σ b (xport σ (!b) j) = j by
      simpa only [Bool.not_not] using xport_flip σ (!b) j]
    rcases common_flip x u with ⟨rfl,k⟩|⟨rfl,k⟩ <;> rcases common_flip y v with ⟨rfl,l⟩|⟨rfl,l⟩
    · exact (ne rfl).elim
    · exact ⟨k,l⟩
    · exact ⟨l,k⟩
    · exact (ne rfl).elim
  · rintro ⟨j,u,v⟩
    exact ⟨(xport σ b j,!b),(j,b),(xport σ b i,!b),by simp,by simp,
      (adj_same ..).mpr u,(adj_flip ..).mpr rfl,((adj_flip ..).mpr rfl).symm,
      (adj_same ..).mpr v.symm⟩

end Drum
end
end SCG.Graph
