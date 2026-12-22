import SCGStampSlots

namespace SCG.Graph.Cylinder
noncomputable section
open Finset
open scoped Classical
variable {s : ℕ}
open Scale

namespace Stamp
variable {S : Stamp s}
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {R : Stamp s} {a : S.Space → V} {b : R.Space → W}

def digits (s : ℕ) := Fintype.card (Σ S : Stamp s, S.Space)
def code (S : Stamp s) (x : S.Space) : Fin (digits s) :=
  Fintype.equivFin (Σ U : Stamp s, U.Space) ⟨S,x⟩

def Address (S : Stamp s) (x : S.Space) :=
  ((S.code x).val, digits s - (S.code x).val)

theorem read {x : S.Space} {y : R.Space}
    (h : (S.Address x).1 ≤ (R.Address y).1) (j : (S.Address x).2 ≤ (R.Address y).2) :
    (⟨S,x⟩ : Σ U : Stamp s, U.Space) = ⟨R,y⟩ := by
  apply (Fintype.equivFin _).injective
  have e : (S.code x).val = (R.code y).val := by
    have := (S.code x).isLt
    have := (R.code y).isLt
    unfold Address at *
    omega
  exact Fin.ext e

/-- The only possible losses of the address comparison are a free
source position or an active target subtree at a payload position. -/
def Accept (S R : Stamp s) (f : V → W) (a : S.Space → V) (b : R.Space → W) :=
  ∀ x y, f (a x) = b y → x ∈ S.noneAt ∨ y ∈ R.carry ∨
    ((S.Address x).1 ≤ (R.Address y).1 ∧ (S.Address x).2 ≤ (R.Address y).2)

theorem base_card (s : ℕ) : Fintype.card (Site (size s)) = size s * size s * 4 := by
  simp [Site,Port,Cell,Corner]

theorem big (S : Stamp s) : defects s < Fintype.card S.Space := by
  have z := low (size s)
  have e : size s ≤ size s * size s := Nat.le_mul_of_pos_right _ (by omega)
  rw [Fintype.card_sum,base_card]
  have := defects_lt s
  omega

theorem missed (S : Stamp s) {u : Set S.Space}
    (v : mass ((Sum.inl : Site (size s) → S.Space) ⁻¹' u) ≤ allowance s) :
    mass u ≤ allowance s + Scale.cap s := by
  let F := (Sum.inl : Site (size s) → S.Space)
  let Q := (Sum.inr : S.Ends → S.Space)
  have h : u ⊆ F '' (F ⁻¹' u) ∪ Q '' Set.univ := by
    rintro (x|y) m
    · exact Or.inl ⟨x,m,rfl⟩
    exact Or.inr ⟨y,Set.mem_univ _,rfl⟩
  exact (mass.mono h).trans ((mass.union ..).trans (Nat.add_le_add
    ((mass.image_le _ _).trans v) ((mass.image_le _ _).trans (mass.all.le.trans S.count))))

def Near (f : V → W) (a : S.Space → V) (b : R.Space → W) :=
  mass (((f ∘ a) ∘ Sum.inl) ⁻¹' Set.range b)ᶜ ≤ allowance s

variable [Fintype W]

theorem Accept.same (h : Accept S R f a b) (v : Near f a b)
    (j : Function.Injective (f ∘ a)) : S = R := by
  by_contra no
  let U := ((f ∘ a) ⁻¹' Set.range b)ᶜ
  let Z := (f ∘ a) ⁻¹' (b '' R.carry)
  have m : mass U ≤ allowance s + Scale.cap s := S.missed v
  have e : mass Z ≤ mass R.carry :=
    (mass.pull _ j _).trans (mass.image_le _ _)
  have t : (Set.univ : Set S.Space) ⊆ U ∪ (S.noneAt ∪ Z) := by
    intro x _
    by_cases w : f (a x) ∈ Set.range b
    · obtain ⟨y,u⟩ := w
      rcases h x y u.symm with k|k|⟨l,r⟩
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr ⟨_,k,u⟩)
      exact (no (Sigma.mk.inj (read l r)).1).elim
    exact Or.inl w
  have p := (mass.mono t).trans ((mass.union ..).trans
    (Nat.add_le_add_left (mass.union ..) _))
  have n := S.big
  have x := mass.image_le S.free Set.univ
  have y := mass.image_le R.pay Set.univ
  rw [Set.image_univ,mass.all,Fintype.card_fin] at x
  rw [Set.image_univ,mass.all,Fintype.card_sum,Fintype.card_bool] at y
  rw [mass.all] at p
  have a : mass S.noneAt ≤ 4 := x
  have b : mass R.carry ≤ grid s + 2 := by simpa [carry,Cell,grid] using y
  unfold defects extra at n
  omega

variable [Fintype V]

theorem Accept.fixed {c : S.Space → W}
    (h : Accept S S f a c) (v : Near f a c) (l : View S.panel.graph G a)
    (t : View S.panel.graph H c) (u : Routing G H f) (p : G.Linked 3) :
    ∀ x, f (a x) = c x := by
  refine S.shells.fixed l t u p S.big ?_ S.free_space S.pay_space S.split ?_
  · exact Nat.add_le_add (S.missed v) S.room
  intro x y e ne
  rcases h x y e with z|z|⟨k,j⟩
  · exact Or.inl z
  · exact Or.inr z
  exact (ne (eq_of_heq (Sigma.mk.inj (read k j)).2)).elim

#print axioms Accept.same
#print axioms Accept.fixed

end Stamp

end
end SCG.Graph.Cylinder
