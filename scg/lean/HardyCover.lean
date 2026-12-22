import HardyQueue
import SCGCover

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}

open Queue

structure CostCover (D : Family P A) (R : A → A → Prop) (γ : O)
    (M : P.Pt → ℕ) (f : A → ℕ) where
  Obj : Type 1
  valid : P.Pt → Obj → Prop
  takes : Obj → A → Prop
  key : Obj → O
  size : Obj → ℕ
  bound : ∀ {s i}, valid s i → key i < κo (j+2)
  ctrl : ∀ {s i}, valid s i → Hull γ (P.names s) (key i)
  fits : ∀ {s i}, valid s i → Named (size i) (ψ (j+2) (key i))
  grow : ∀ {s s' i}, P.ext s s' → valid s i → valid s' i
  split : ∀ {s i x}, valid s i → D.on s x → takes i x →
    ∃ L : List Obj, (∀ i' ∈ L, valid s i' ∧ key i' < key i) ∧
      (∀ s', P.ext s s' → ∀ y, D.on s' y → takes i y → ¬R x y → ∃ i' ∈ L, takes i' y) ∧
      ∀ d, size i ≤ 2^d → load size L ≤ 2^(max d (M s)+f x)

namespace CostCover

def cover (g : CostCover D R γ M f) : Cover D R γ where
  Item := g.Obj
  valid := g.valid
  accepts := g.takes
  key := g.key
  bound := g.bound
  ctrl := g.ctrl
  grow := g.grow
  split v d a := by
    obtain ⟨L,u,w,_⟩ := g.split v d a
    exact ⟨L,u,w⟩

variable {g : CostCover D R γ M f} {L : List g.Obj}

theorem score_cost (e : ∀ i ∈ L, g.valid s i) :
    Named (load g.size L) (g.cover.value L) := by
  induction L with
  | nil => exact Named.zero
  | cons i L ih =>
    rw [load_cons]
    exact (g.fits (e i (List.mem_cons_self ..))).add
      (ih (fun j a => e j (List.mem_cons_of_mem _ a)))

theorem replace (h : g.cover.State s l L) (w : load g.size L ≤ 2^d)
    (e : P.ext s s') (v : D.on s' x) (fresh : Fresh R l x) :
    ∃ N : List g.Obj, g.cover.State s' (x::l) N ∧ g.cover.value N < g.cover.value L ∧
      load g.size N ≤ 2^(max d (M s')+f x+1) := by
  obtain ⟨i,m,a⟩ := h.covers s' e x v fresh
  obtain ⟨U,u,p,q⟩ := g.split (g.grow e (h.valid _ m)) v a
  obtain ⟨N,b,c,z,t⟩ := replace_load g.size (g.bound (h.valid _ m)) (fun j i => (u j i).2) L m h.sorted
  refine ⟨N,⟨c,?_,?_⟩,z,?_⟩
  · intro j k
    exact (b.only j k).elim (fun a => (u j a).1) (fun a => g.grow e (h.valid j a))
  · intro y a' o r f'
    obtain ⟨k,m,h'⟩ := h.covers y (P.trans e a') o r (fun _ l => f' _ (List.mem_cons_of_mem _ l))
    by_cases eq : k = i
    · subst k
      obtain ⟨z,k,u⟩ := p y a' o r h' (f' x (List.mem_cons_self ..))
      exact ⟨z,b.add _ k,u⟩
    exact ⟨k,b.save _ m eq,h'⟩
  rw [Nat.pow_succ,Nat.mul_two]
  have i := w.trans (Nat.pow_le_pow_right Nat.zero_lt_two
    (show d ≤ max d (M s')+f x by omega))
  exact t.trans (Nat.add_le_add i (q d ((load_mem m).trans w)))

theorem priced_state (g : CostCover D R γ M f) (b : Λ ≤ γ) (u : Hull Λ ∅ γ)
    {s : P.Pt} {l : List A} (L : List g.Obj) (h : g.cover.State s l L)
    (d : ℕ) (c : Short d γ) (t : j+2 ≤ d) (p : load g.size L ≤ 2^d) :
    Sized D R (fee γ j) M (fun x => f x + 4) s l
      (ψ j (γ + 1 + g.cover.value L)) (d+3) := by
  have w := Cover.window b u h
  have a : Short d (g.cover.value L) := (score_cost (g := g) h.valid).more p
  have m := (c.add_one.add (a.more (Nat.le_succ _))).psi w.self (by omega)
  refine Sized.mk w.bound m ?_
  intro s' x e v r
  obtain ⟨N,q,y,j'⟩ := replace (g := g) h p e v r
  have t' : d ≤ max d (M s')+f x+1 := by omega
  refine ⟨_,(Cover.window b u q).strict (add_lt_add_right y _),
    (priced_state g b u N q _ (c.more t') (t.trans t') j').more ?_⟩
  omega
termination_by g.cover.value L
decreasing_by exact y

theorem priced (g : CostCover D R γ M f) (b : Λ ≤ γ) (u : Hull Λ ∅ γ)
    (c : Short d γ) (t : j+2 ≤ d)
    (init : ∀ s, ∃ L : List g.Obj, (∀ i ∈ L, g.valid s i) ∧
      (∀ s', P.ext s s' → ∀ x, D.on s' x → ∃ i ∈ L, g.takes i x) ∧
      load g.size L ≤ 2^(M s+d)) :
    Priced D R (fee γ j) M (d+3) (fun x => f x + 4) := by
  intro s
  obtain ⟨L,v,w,z⟩ := init s
  have h : g.cover.State s [] (order g.key L) := by
    refine ⟨sorted ..,fun i a => v _ (mem_sort.mp a),?_⟩
    intro s' p x h _
    obtain ⟨i,k,m⟩ := w s' p x h
    exact ⟨i,mem_sort.mpr k,m⟩
  have q := priced_state g b u _ h (M s+d) (c.more (Nat.le_add_left ..)) (by omega)
    ((sorted_load ..).le.trans z)
  exact ⟨_,ψ_small _ _,q.more (by omega)⟩

end CostCover

#print axioms CostCover.priced

end
end SCG.Hardy
