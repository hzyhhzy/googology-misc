import SCGThrough
import SCGCellCyclic

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable [Fintype V] [Fintype W] {k : ℕ}

structure Marked (G : Graph V) [Fintype V] where
  side : Set V
  num : G.Number side

def Stored (G : Graph V) (t : Set V) (k : ℕ) (n : Marked G) :=
  k ≤ G.width t ∧ G.width n.side = k ∧ n.sideᶜ.Nonempty ∧ t ⊆ n.side ∧ G.Interval k t n.side

theorem self_stored (n : G.Number t) (h : tᶜ.Nonempty) :
    G.Stored t (G.width t) ⟨t,n⟩ := by
  refine ⟨le_rfl,rfl,h,Set.Subset.rfl,?_⟩
  intro s a b
  rw [Set.Subset.antisymm a b]

/-- At each level keep the most recent ancestor that can still be reached
through intermediate cuts of at least that width. -/
structure Trace (G : Graph V) [Fintype V] (s : Set V) where
  num : G.Number s
  prev : ℕ → Option (Marked G)
  here : prev (G.width s) = some ⟨s,num⟩
  valid : ∀ ⦃k n⦄, prev k = some n → G.Stored s k n

namespace Trace
variable (a : G.Trace s)

def root (n : G.Number s) (h : sᶜ.Nonempty) : G.Trace s where
  num := n
  prev k := if k = G.width s then some ⟨s,n⟩ else none
  here := if_pos rfl
  valid := by
    intro k m p
    split at p
    next v => cases p; rw [v]; exact self_stored _ h
    next => contradiction

def toNum (k : ℕ) (d : H.Number b) :=
  ∃ n, a.prev k = some n ∧ n.num.Fits d

theorem atNum (d : H.Number b) : a.toNum (G.width s) d ↔ a.num.Fits d := by
  unfold toNum
  simp only [a.here,Option.some.injEq,exists_eq_left']

theorem update (h : G.Shore s) (c : G.Shore t) (sub : t ⊆ s)
    (m : G.Interval (min (G.width t) (G.width s)) t s)
    {n : Marked G} (p : a.prev k = some n) (l : k ≤ G.width t) :
    G.Stored t k n := by
  obtain ⟨w,e,q,d,r⟩ := a.valid p
  have u : G.Interval k t s := fun _ a b => (le_min l w).trans (m _ a b)
  exact ⟨l,e,q,sub.trans d,r.trans u h c.joined.some q sub d⟩

theorem next_num (h : G.Shore s) (c : G.Shore t) (sub : t ⊆ s)
    (m : G.Interval (min (G.width t) (G.width s)) t s) :
    ∃ z : G.Number t, ∀ n, a.prev (G.width t) = some n → z.Fits n.num := by
  cases v : a.prev (G.width t) with
  | none => exact ⟨G.numbered _,fun _ p => by contradiction⟩
  | some n =>
    obtain ⟨_,w,_,d,r⟩ := a.update h c sub m v le_rfl
    obtain ⟨z,k⟩ := Interval.number (by rwa [w]) d w.symm n.num
    exact ⟨z,by intro u eq; cases eq; exact k⟩

def keeps (a : G.Trace s) (c : G.Trace t) :=
  ∀ k, k ≤ G.width t → ∀ n, a.prev k = some n → c.toNum k n.num

theorem descend (h : G.Shore s) (c : G.Shore t) (sub : t ⊆ s)
    (m : G.Interval (min (G.width t) (G.width s)) t s) :
    ∃ l : G.Trace t, a.keeps l := by
  obtain ⟨z,k⟩ := a.next_num h c sub m
  let l : G.Trace t := {
    num := z
    prev j := if j = G.width t then some ⟨t,z⟩ else if j < G.width t then a.prev j else none
    here := if_pos rfl
    valid := by
      intro j n p
      split at p
      next e => cases p; rw [e]; exact self_stored _ c.out
      next =>
        split at p
        next v => exact a.update h c sub m p v.le
        next => contradiction
  }
  refine ⟨l,?_⟩
  intro j b n p
  rcases b.eq_or_lt with e|e
  · subst j
    exact (l.atNum _).mpr (k n p)
  exact ⟨n,(if_neg e.ne).trans ((if_pos e).trans p),Number.Fits.refl _⟩

theorem keeps.toNum {a : G.Trace s} {l : G.Trace t} {n : H.Number b}
    (d : a.keeps l) (w : k ≤ G.width t) (u : a.toNum k n) : l.toNum k n := by
  obtain ⟨p,h,r⟩ := u
  obtain ⟨q,j,f⟩ := d k w p h
  exact ⟨_,j,f.trans r⟩

#print axioms descend
end Trace

end
end SCG.Graph
