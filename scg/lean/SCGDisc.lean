import SCGCurrent
/-! A disk certificate by a parity identity on its boundary. -/
namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
variable {a b c d : List (Dart V)} {A : Set V} {x' y' : Dart V → Bit}

def Quiet (x y : Dart V → Bit) (v : V) :=
  (∀ i, x (v,i) = 0) ∨ (∀ i, y (v,i) = 0)

def LocEq (x y : Dart V → Bit) (v : V) := ∀ i, x (v,i) = y (v,i)

structure Balanced (G : Graph V) (s : Set V) (x : Dart V → Bit) : Prop where
  symm : G.Sym x
  even : EvenOn x s

theorem Balanced.sub (h : G.Balanced s x) (l : t ⊆ s) : G.Balanced t x :=
  ⟨h.symm,fun _ v => h.even _ (l v)⟩

theorem Balanced.zero (G : Graph V) (s : Set V) : G.Balanced s 0 :=
  ⟨fun _ => rfl,fun _ _ => by simp [charge]⟩

/-- Two pairs of currents. At vertices of A, the pair is swapped.
Elsewhere it is unchanged, or at least one member of each pair vanishes. -/
structure Test (G : Graph V) (s A : Set V) (x y x' y' : Dart V → Bit) : Prop where
  fst : G.Balanced s x
  snd : G.Balanced s y
  third : G.Balanced s x'
  fourth : G.Balanced s y'
  swap : ∀ v ∈ s, v ∈ A → LocEq x y' v ∧ LocEq y x' v
  same : ∀ v ∈ s, v ∉ A → (LocEq x x' v ∧ LocEq y y' v) ∨ (Quiet x y v ∧ Quiet x' y' v)

theorem Test.sub (h : G.Test s A x y x' y') (l : t ⊆ s) : G.Test t A x y x' y' :=
  ⟨h.fst.sub l,h.snd.sub l,h.third.sub l,h.fourth.sub l,
    fun _ v => h.swap _ (l v),fun _ v => h.same _ (l v)⟩

theorem Test.product (h : G.Test s A x y x' y') (m : p.1 ∈ s) :
    x p * y p = x' p * y' p := by
  obtain ⟨v,i⟩ := p
  by_cases w : v ∈ A
  · obtain ⟨a,b⟩ := h.swap v m w
    rw [a i,b i,mul_comm]
  rcases h.same v m w with ⟨a,b⟩|⟨a,b⟩
  · rw [a i,b i]
  rcases a with a|a <;> rcases b with b|b <;> simp [a i,b i]

structure Belt (G : Graph V) (s : Set V) (a : List (Dart V)) : Prop where
  nd : a.Nodup
  spec : ∀ p, p ∈ a ↔ G.Out s p

variable [Fintype V]

theorem Belt.sum (h : G.Belt s a) (x : Dart V → Bit) :
    tot x a = ∑ p ∈ G.rim s, x p := by
  have e : a.toFinset = G.rim s := by ext p; simp [h.spec]
  exact (List.sum_toFinset x h.nd).symm.trans (by rw [e])

theorem Belt.zero (h : G.Belt s a) (reg : G.Full) (v : G.Balanced s x) : tot x a = 0 := by
  rw [h.sum,← parity reg v.symm]
  exact sum_eq_zero fun i m => v.even i (mem_filter.mp m).2

def regionSum (s A : Set V) (x : Dart V → Bit) :=
  ∑ v ∈ univ.filter (fun v => v ∈ s ∧ v ∈ A), charge x v

structure Disc (G : Graph V) (s : Set V) (a : List (Dart V)) : Prop extends Belt G s a where
  full : G.Full
  pair : ∀ A x y x' y', G.Test s A x y x' y' →
    inter x y a + inter x' y' a = regionSum s A (x*y)

namespace Disc

theorem rotate (h : G.Disc s (a ++ b)) : G.Disc s (b ++ a) := by
  refine ⟨⟨by rw [List.nodup_append_comm]; exact h.nd,by
    intro p
    rw [← h.spec]
    simp [or_comm]⟩,h.full,?_⟩
  intro A x y x' y' k
  have r := h.toBelt
  rw [← Bit.rotate (r.zero h.full k.fst) (r.zero h.full k.snd),
      ← Bit.rotate (r.zero h.full k.third) (r.zero h.full k.fourth)]
  exact h.pair _ _ _ _ _ k

theorem singleton (reg : G.Full) (h : G.Belt {v} a) : G.Disc {v} a := by
  refine ⟨h,reg,?_⟩
  intro A x y x' y' k
  have z : ∀ p ∈ a, p.1 = v := fun p hp => ((h.spec p).mp hp).1
  have loc {x y} (g : LocEq x y v) : ∀ p ∈ a, x p = y p := by
    rintro ⟨w,i⟩ hp
    obtain rfl : w = v := z _ hp
    exact g _
  have off {x y} (g : Quiet x y v) : inter x y a = 0 := by
    rcases g with g|g
    · exact inter_zero_left (loc (y := 0) g)
    exact inter_zero_right (loc (y := 0) g)
  by_cases e : v ∈ A
  · obtain ⟨p,q⟩ := k.swap v rfl e
    rw [← inter_congr (loc q) (loc p)]
    have m := inter_flip x y a
    rw [h.zero reg k.fst,zero_mul,Bit.right] at m
    rw [m]
    have eq : dot x y a = ∑ z ∈ G.rim {v}, (x*y) z := h.sum _
    rw [eq,← parity reg (k.fst.symm.mul k.snd.symm)]
    unfold regionSum
    have f : ∀ w : V, w ∈ ({v} : Set V) ∧ w ∈ A ↔ w ∈ ({v} : Set V) :=
      fun w => ⟨And.left,fun z => ⟨z,(show w = v from z).symm ▸ e⟩⟩
    exact sum_congr (by ext w; simp only [mem_filter,f]) (fun _ _ => rfl)
  · have t : regionSum {v} A (x*y) = 0 := by
      have z : ∀ w : V, ¬(w ∈ ({v} : Set V) ∧ w ∈ A) :=
        fun _ h => e ((show _ = v from h.1) ▸ h.2)
      simp only [regionSum,z,filter_false,sum_empty]
    rw [t]
    rcases k.same v rfl e with ⟨p,q⟩|⟨p,q⟩
    · rw [inter_congr (loc p) (loc q),twice]
    rw [off p,off q,zero_add]

theorem separate (h : G.Disc s a) (u : G.Balanced s x) (v : G.Balanced s y)
    (k : ∀ z ∈ s, Quiet x y z) : inter x y a = 0 := by
  have t : G.Test s ∅ x y 0 0 :=
    ⟨u,v,Balanced.zero _ _,Balanced.zero _ _,by simp,
      fun z hz _ => Or.inr ⟨k z hz,Or.inl (fun _ => rfl)⟩⟩
  have l := h.pair _ _ _ _ _ t
  rw [inter_zero_left (x := 0) (y := 0) (fun _ _ => rfl),add_zero] at l
  simpa [regionSum] using l

#print axioms singleton
#print axioms separate
end Disc

end
end SCG.Graph
