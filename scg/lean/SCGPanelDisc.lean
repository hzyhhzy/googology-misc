import SCGPanelTrim

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
namespace Panel
variable {T : Type} [Size n] {P : Panel n T} {a : Site n ⊕ T → V} {b : Bool} {x : T}
def tops (a : Site n ⊕ T → V) (c : List T) : List (Dart V) :=
  c.map (fun i => (a (.inr i),2))

def tips (a : Site n ⊕ T → V) (c : List T) : Set V :=
  {v | ∃ i ∈ c, a (.inr i) = v}

variable {c : List T} {s : Set V}

theorem contact (h : View P.graph G a) (x : T) :
    G.backList (P.pairs a x) = [(a (.inr x),1),(a (.inr x),0)] := by
  have e (b : Bool) : G.mate (a (.inl (P.foot x b)),2) =
      (a (.inr x),if b then (1:Slot) else 0) :=
    (congrArg G.mate (incident h x b)).symm.trans (G.flip _)
  simp [pairs,backList,e]

theorem ordered_old (h : View P.graph G a) (p : Dart V) (hp : p ∈ P.trail a c) :
    ∃ i, (G.mate p).1 = a (.inr i) := by
  obtain ⟨x,_,k⟩ := List.mem_flatMap.mp hp
  have u : G.mate p ∈ G.backList (P.pairs a x) := mem_backList.mpr (by rwa [flip_flip])
  rw [contact h x] at u
  refine ⟨x,?_⟩
  rcases List.mem_cons.mp u with e|e
  · rw [e]
  rw [List.mem_singleton.mp e]

variable [Fintype V]

theorem old_disc (h : View P.graph G a) (r : G.Full) (k : P.Sorted c) (all : ∀ t, t ∈ c) :
    G.Disc (Set.range (a ∘ Sum.inl)) (P.trail a c) := by
  have g := trim h (line_pairs n) (run n).sorted k (by simp [all]) (rest := [])
    (s := Set.range (a ∘ Sum.inl)) (by simpa using closed h r)
  rw [List.append_nil] at g
  apply g.finish
  intro p v
  obtain ⟨t,e⟩ := ordered_old h p v
  rintro ⟨x,l⟩
  cases h.inj (l.trans e)

theorem expand (h : View P.graph G a) (z : c.Nodup)
    (u : ∀ t ∈ c, a (.inr t) ∉ s) {rest : List (Dart V)}
    (g : G.Sheet s (P.trail a c ++ rest)) :
    G.Sheet (s ∪ tips a c) (tops a c ++ rest) := by
  induction c generalizing rest with
  | nil => simpa [tips,tops,trail] using g
  | cons x c ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp z
    have x0 := u _ List.mem_cons_self
    have sub (t) (m : t ∈ c) := u t (List.mem_cons_of_mem x m)
    have l : G.Sheet s (P.pairs a x ++ (P.trail a c ++ rest)) := by
      simpa [trail] using g
    have v := l.rotate
    rw [List.append_assoc] at v
    have q := ih nd sub v
    rw [← List.append_assoc] at q
    have w : Disjoint (s ∪ tips a c) {a (.inr x)} := by
      apply Set.disjoint_singleton_right.mpr
      rintro (m|⟨y,b,e⟩)
      · exact x0 m
      exact ne (Sum.inr.inj (h.inj e) ▸ b)
    have add := q.zip (Sheet.vertex g.full (a (.inr x)) 1 0 2 (by decide) (by decide)
      (by decide)) (d := [(a (.inr x),2)]) (c := [(a (.inr x),1),(a (.inr x),0)]) (contact h x) w
    have e : s ∪ tips a (x::c) = s ∪ tips a c ∪ {a (.inr x)} := by
      ext v
      simp only [tips,Set.mem_union,Set.mem_ofPred_eq,List.mem_cons,Set.mem_singleton_iff]
      grind
    rw [e]
    exact add.rotate

theorem sheet (h : View P.graph G a) (r : G.Full) (k : P.Sorted c) (all : ∀ t, t ∈ c) :
    G.Sheet (Set.range a) (tops a c) := by
  have f : ∀ t ∈ c, a (.inr t) ∉ Set.range (a ∘ Sum.inl) := by
    rintro t _ ⟨v,m⟩
    cases h.inj m
  have g := expand h k.nd f (rest := []) (by simpa using (old_disc h r k all).sheet)
  have e : Set.range (a ∘ Sum.inl) ∪ tips a c = Set.range a := by
    ext v
    constructor
    · rintro (⟨x,rfl⟩|⟨y,_,rfl⟩) <;> exact ⟨_,rfl⟩
    rintro ⟨x|y,rfl⟩
    · exact Or.inl ⟨x,rfl⟩
    exact Or.inr ⟨y,all y,rfl⟩
  rwa [e,List.append_nil] at g

#print axioms old_disc
#print axioms sheet

end Panel

end Cylinder

end
end SCG.Graph
