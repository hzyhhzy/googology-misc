import SCGRimTrace

namespace SCG
noncomputable section
open scoped Classical
variable {V W I J : Type} {R : V → V → Prop} {S : W → W → Prop}
  {s t u : Set V} {x y z : V}
open Finset
variable {n k : ℕ}

def Consecutive (x y : ℕ) : Prop := x + 1 = y ∨ y + 1 = x

abbrev Cell (n : ℕ) := Fin n × Fin n

def Grid (p q : Cell n) :=
  p.1 = q.1 ∧ Consecutive p.2.val q.2.val ∨ p.2 = q.2 ∧ Consecutive p.1.val q.1.val

theorem Grid.symm {a b : Cell n} (m : Grid a b) : Grid b a :=
  m.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.1.symm,h.2.symm⟩)

theorem line_connected (i : Fin n) :
    Joined (fun x y : Fin n => Consecutive x.val y.val) Set.univ := by
  obtain _|m := n
  · exact Fin.elim0 i
  refine ⟨⟨i,Set.mem_univ _⟩,?_⟩
  intro P step j _ p z _
  have up (a b : Fin (m+1)) (u : a ≤ b) (go : ∀ x y : Fin (m+1), x.val + 1 = y.val → P x → P y)
      (h : P a) : P b := by
    induction b using Fin.induction with
    | zero =>
      have e : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero u)
      exact e ▸ h
    | succ b ih =>
      rcases u.eq_or_lt with rfl|l
      · exact h
      exact go b.castSucc b.succ rfl (ih (by exact Nat.le_of_lt_succ l))
  have low (a b : Fin (m+1)) (u : b ≤ a) (h : P a) : P b := by
    induction a using Fin.induction with
    | zero =>
      have e : b = 0 := Fin.ext (Nat.eq_zero_of_le_zero u)
      exact e.symm ▸ h
    | succ a ih =>
      rcases u.eq_or_lt with rfl|l
      · exact h
      exact ih (Nat.le_of_lt_succ l) (step _ (Set.mem_univ _) _ (Set.mem_univ _) (.inr rfl) h)
  rcases le_total j z with l|l
  · exact up j z l (fun x y e => step _ (Set.mem_univ x) _ (Set.mem_univ y) (.inl e)) p
  exact low j z l p

namespace Grid
def row (i : Fin n) : Set (Cell n) := {p | p.1 = i}
def col (j : Fin n) : Set (Cell n) := {p | p.2 = j}
def cross (v : Cell n) := row v.1 ∪ col v.2

theorem row_connected (i : Fin n) : Joined Grid (row i) := by
  have e : row i = (fun j => (i,j)) '' (Set.univ : Set (Fin n)) := by
    ext ⟨x,y⟩
    simp [row,eq_comm]
  rw [e]
  exact (line_connected i).image _ (fun x _ y _ h => Or.inr (Or.inl ⟨rfl,h⟩))

theorem col_connected (i : Fin n) : Joined Grid (col i) := by
  have e : col i = (fun j => (j,i)) '' (Set.univ : Set (Fin n)) := by
    ext ⟨x,y⟩
    simp [col,eq_comm]
  rw [e]
  exact (line_connected i).image _ (fun x _ y _ h => Or.inr (Or.inr ⟨rfl,h⟩))

theorem bramble (n : ℕ) : Bramble Grid (cross (n := n)) := by
  constructor
  · intro v
    exact (row_connected _).union (col_connected _) (fun _ _ => Grid.symm)
      (Touches.meet (x := v) rfl rfl)
  · intro i j
    exact Touches.meet (x := (i.1,j.2)) (.inl rfl) (.inr rfl)

theorem size (t : Finset (Cell n)) (h : ∀ i, ∃ x ∈ cross i, x ∈ t) : n ≤ t.card := by
  by_contra! small
  have miss (f : Cell n → Fin n) : ∃ i, i ∉ t.image f := by
    by_contra! no
    have e : t.image f = univ := eq_univ_of_forall no
    have m : (t.image f).card < n := card_image_le.trans_lt small
    simp [e] at m
  obtain ⟨i,hi⟩ := miss Prod.fst
  obtain ⟨j,hj⟩ := miss Prod.snd
  obtain ⟨x,a,b⟩ := h (i,j)
  rcases a with h|h
  · exact hi (mem_image.mpr ⟨x,b,h⟩)
  exact hj (mem_image.mpr ⟨x,b,h⟩)
end Grid

abbrev Clique (I : Type) : I → I → Prop := (· ≠ ·)

theorem clique_bramble (I : Type) : Bramble (Clique I) (fun i : I => {i}) := by
  refine ⟨fun _ => Joined.single _,?_⟩
  intro i j
  exact ⟨i,rfl,j,rfl,em _⟩

theorem Rim.Spans.grid {D : Rim S k} {m : Minor (Grid (n := n)) S} (h : D.Spans m) :
    n ≤ 3*k := by
  obtain ⟨t,u,g⟩ := h.pierce (Grid.bramble n)
  exact (Grid.size t g).trans u

theorem Rim.Spans.clique [Fintype I] {D : Rim S k} {m : Minor (Clique I) S}
    (h : D.Spans m) : Fintype.card I ≤ 3*k := by
  obtain ⟨t,u,g⟩ := h.pierce (clique_bramble I)
  have e : t = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x,a,b⟩ := g i
    exact (show x = i from a) ▸ b
  simpa [e] using u

#print axioms Rim.Spans.grid
#print axioms Rim.Spans.clique

end
end SCG
