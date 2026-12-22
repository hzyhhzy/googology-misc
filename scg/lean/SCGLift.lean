import SCGArms
import SCGPlacement

/-! Lifting torsos with arbitrary branch choices in a 3-edge-connected graph. -/
namespace SCG.Graph
noncomputable section
variable {W X : Type} {H : Graph W} {K : Graph X} {π : W → X} {g : X → W}
  {t : Torso H K π} {q r : Dart W} {p m : Dart X}

namespace Torso.Arms

def Reverse (b : t.Arms g) (q : Dart W) (p : Dart X) :=
  π (H.mate q).1 = π q.1 ∧ b.Forward (H.mate q) (K.mate p)

def Runs (b : t.Arms g) (q : Dart W) (p : Dart X) := b.Forward q p ∨ b.Reverse q p

variable {b : t.Arms g}

namespace Reverse

theorem src (h : b.Reverse q p) : π q.1 = (K.mate p).1 := h.1.symm.trans h.2.src

theorem neg (h : b.Reverse q p) : (b.fan (π q.1)).u q = -1 := by
  have k := h.2.pos
  rw [h.1,Flow.flip] at k
  omega

theorem internal (h : b.Reverse q p) : q.1 ≠ g (π q.1) :=
  ((b.fan _).internal h.neg rfl).1

theorem same (h : b.Reverse q p) (k : b.Reverse r m) (e : q.1 = r.1) : q = r := by
  have u := k.neg
  rw [← e] at u
  exact (b.fan _).same rfl h.internal e (h.neg.trans u.symm) (by rw [h.neg]; decide)

end Reverse

namespace Runs

theorem rev (h : b.Runs q p) : b.Runs (H.mate q) (K.mate p) := by
  rcases h with h|h
  · by_cases e : π (H.mate q).1 = π q.1
    · right
      simp only [Reverse,flip_flip,e,h,and_self]
    exact Or.inl (Forward.from_wire b (t.reverse (h.cross e)))
  exact Or.inl h.2

theorem unique (h : b.Runs q p) (k : b.Runs q m) : p = m := by
  rcases h with h|h <;> rcases k with k|k
  · exact h.unique k
  · have l := h.pos
    have r := k.neg
    omega
  · have l := h.neg
    have r := k.pos
    omega
  exact K.flip.injective (h.2.unique k.2)

theorem used (h : b.Runs q p) : H.Used q ∧ K.Used p := by
  refine ⟨fun e => ?_,b.full.used p⟩
  have k := h.rev
  rw [e] at k
  exact b.full.used p (k.unique h)

theorem same [Finite W] (h : b.Runs q p) (k : b.Runs r p) (e : q.1 = r.1) : q = r := by
  rcases h with h|h <;> rcases k with k|k
  · exact h.same k e
  · exact (b.full p (k.src.symm.trans ((congrArg π e.symm).trans h.src))).elim
  · exact (b.full p (h.src.symm.trans ((congrArg π e).trans k.src))).elim
  exact h.same k e

theorem branch [Finite W] (b : t.Arms g) (x : X) (p : Dart X) :
    (∃ i, b.Runs (g x,i) p) ↔ p.1 = x ∧ K.Used p := by
  constructor
  · rintro ⟨i,h|h⟩
    · exact ⟨h.src.symm.trans (b.right _),b.full.used p⟩
    · exact (h.internal (congrArg g (b.right x).symm)).elim
  · rintro ⟨rfl,_⟩
    obtain ⟨i,h⟩ := Forward.at_start b p
    exact ⟨i,Or.inl h⟩

theorem turn {w : W} {i : Slot} (hw : w ∉ Set.range g) (h : b.Runs (w,i) p) :
    ∃ j, b.Runs (w,j) (K.mate p) := by
  rcases h with h|h
  · obtain ⟨q,k,v⟩ := h.turn (fun e => hw ⟨_,e.symm⟩)
    have r : b.Runs (H.mate q) (K.mate p) := (show b.Runs q p from Or.inl k).rev
    exact ⟨_,show b.Runs (w,(H.mate q).2) (K.mate p) from
      (show H.mate q = (w,(H.mate q).2) from Prod.ext v rfl) ▸ r⟩
  · have eq : π (H.mate (H.mate (w,i))).1 = π (H.mate (w,i)).1 := by
      rw [flip_flip,h.1]
    obtain ⟨⟨u,j⟩,k,e⟩ := h.2.through eq
    rw [flip_flip] at e
    obtain rfl : u = w := e
    exact ⟨j,Or.inl k⟩

end Runs

def lift [Finite W] (b : t.Arms g) : Routing K H g where
  inj := Function.LeftInverse.injective (g := π) b.right
  arc := b.Runs
  used h := h.used
  unique h k := h.unique k
  distinct h k := congrArg Prod.snd (h.same k rfl)
  reverse h := h.rev
  branch := Runs.branch b
  turn := Runs.turn

end Torso.Arms

theorem Atlas.flexible {I : Type} {X : I → Type} {K : ∀ i, Graph (X i)}
    [Fintype W] (d : Atlas H K) (l : H.Linked 3)
    (onto : ∀ i, Function.Surjective (d.site i)) (c : ∀ i, Bulk (d.Core i)) :
    d.Flexible := by
  refine ⟨onto,c,?_⟩
  intro i h k
  obtain ⟨b⟩ := (d.part i).arms l k (fun x => by
    obtain ⟨w,ne,_⟩ := d.third i x x
    exact ⟨w,ne⟩)
  exact ⟨b.lift⟩

#print axioms Atlas.flexible
end
end SCG.Graph
