import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
Finite undirected subcubic multigraphs, with three slots at each vertex.
The involution exchanges the two ends of an edge. Its fixed points are
empty slots, so a loop uses two distinct slots. No ordering of the slots
is required to be preserved by a topological model.
-/
namespace SCG

abbrev Slot := Fin 3
abbrev Dart (V : Type) := V × Slot

structure Graph (V : Type) where
  mate : Dart V → Dart V
  flip : Function.Involutive mate

namespace Graph
variable {V W X : Type} {G : Graph V} {H : Graph W} {K : Graph X}

@[simp] theorem flip_flip (G : Graph V) (p : Dart V) : G.mate (G.mate p) = p := G.flip p

def Used (G : Graph V) (p : Dart V) : Prop := G.mate p ≠ p

@[simp] theorem used_mate (G : Graph V) (p : Dart V) : G.Used (G.mate p) ↔ G.Used p := by
  simp only [Used,flip_flip,ne_comm]

structure Simple (G : Graph V) : Prop where
  noLoop : ∀ p, G.Used p → (G.mate p).1 ≠ p.1
  noParallel : ∀ v i j, G.Used (v,i) → G.Used (v,j) →
    (G.mate (v,i)).1 = (G.mate (v,j)).1 → i = j

def CubicAt (G : Graph V) (v : V) : Prop := ∀ i, G.Used (v,i)

/-- Local certificate for routing undirected edges through a host graph.
A label on a host dart is the source dart going in that direction.
At a non-branch, the labels pair off with their opposites. There can be
at most one such pair since a vertex has only three slots. Extra closed
components carrying a label are harmless. -/
structure Routing (G : Graph V) (H : Graph W) (f : V → W) where
  inj : Function.Injective f
  arc : Dart W → Dart V → Prop
  used : ∀ {q p}, arc q p → H.Used q ∧ G.Used p
  unique : ∀ {q p p'}, arc q p → arc q p' → p = p'
  distinct : ∀ {w i j p}, arc (w,i) p → arc (w,j) p → i = j
  reverse : ∀ {q p}, arc q p → arc (H.mate q) (G.mate p)
  branch : ∀ v p, (∃ i, arc (f v,i) p) ↔ p.1 = v ∧ G.Used p
  turn : ∀ {w i p}, w ∉ Set.range f → arc (w,i) p → ∃ j, arc (w,j) (G.mate p)

def Top (G : Graph V) (H : Graph W) : Prop := ∃ f, Nonempty (Routing G H f)

namespace Routing
variable {f : V → W} {g : W → X}

def idRouting (G : Graph V) : Routing G G id where
  inj := Function.injective_id
  arc q p := q = p ∧ G.Used p
  used := by rintro _ _ ⟨rfl,u⟩; exact ⟨u,u⟩
  unique := by rintro _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩; rfl
  distinct := by rintro _ _ _ _ ⟨rfl,_⟩ ⟨e,_⟩; exact (congrArg Prod.snd e).symm
  reverse := by rintro _ _ ⟨rfl,u⟩; exact ⟨rfl, (used_mate ..).mpr u⟩
  branch := by rintro v ⟨w,p⟩; simp [eq_comm]
  turn := by intro w _ _ h; exact (h ⟨w,rfl⟩).elim

theorem collide : ∀ i j k l : Slot, i ≠ l → j ≠ k → i ≠ k → j ≠ l → k ≠ l → i = j := by
  decide

def comp (a : Routing G H f) (b : Routing H K g) : Routing G K (g ∘ f) where
  inj := b.inj.comp a.inj
  arc r p := ∃ q, b.arc r q ∧ a.arc q p
  used := by rintro _ _ ⟨_,h,k⟩; exact ⟨(b.used h).1,(a.used k).2⟩
  unique := by
    rintro _ _ _ ⟨q,h,k⟩ ⟨q',h',k'⟩
    exact a.unique k ((b.unique h h').symm ▸ k')
  distinct := by
    rintro w i j p ⟨⟨v,i'⟩,h,k⟩ ⟨⟨v',j'⟩,h',k'⟩
    by_cases hw : w ∈ Set.range g
    · obtain ⟨u,rfl⟩ := hw
      obtain rfl : v = u := ((b.branch u _).mp ⟨i,h⟩).1
      obtain rfl : v' = v := ((b.branch v _).mp ⟨j,h'⟩).1
      obtain rfl := a.distinct k k'
      exact b.distinct h h'
    · obtain ⟨i'',hi⟩ := b.turn hw h
      obtain ⟨j'',hj⟩ := b.turn hw h'
      by_cases e : (v,i') = (v',j')
      · exact b.distinct h (e.symm ▸ h')
      have ne1 : i ≠ j'' := by
        rintro rfl
        exact (a.used k).2 (a.unique (b.unique h hj ▸ k) (a.reverse k') |>.symm)
      have ne2 : j ≠ i'' := by
        rintro rfl
        exact (a.used k).2 (a.unique (b.unique h' hi ▸ k') (a.reverse k) |>.symm)
      have ne3 : i ≠ i'' := by
        rintro rfl
        exact (b.used h).2 (b.unique h hi).symm
      have ne4 : j ≠ j'' := by
        rintro rfl
        exact (b.used h').2 (b.unique h' hj).symm
      have ne5 : i'' ≠ j'' := by
        rintro rfl
        exact e (H.flip.injective (b.unique hi hj))
      exact collide _ _ _ _ ne1 ne2 ne3 ne4 ne5
  reverse := by rintro _ _ ⟨q,h,k⟩; exact ⟨_,b.reverse h,a.reverse k⟩
  branch := by
    intro v p
    constructor
    · rintro ⟨i,⟨w,j⟩,h,k⟩
      obtain rfl : w = f v := ((b.branch (f v) _).mp ⟨i,h⟩).1
      exact (a.branch v _).mp ⟨j,k⟩
    · intro hh
      obtain ⟨j,k⟩ := (a.branch v _).mpr hh
      obtain ⟨i,h⟩ := (b.branch (f v) _).mpr ⟨rfl,(a.used k).1⟩
      exact ⟨i,_,h,k⟩
  turn := by
    rintro w i p hw ⟨⟨u,j⟩,h,k⟩
    by_cases e : w ∈ Set.range g
    · obtain ⟨z,rfl⟩ := e
      obtain rfl : u = z := ((b.branch z _).mp ⟨i,h⟩).1
      have uu : u ∉ Set.range f := by
        rintro ⟨v,rfl⟩
        exact hw ⟨v,rfl⟩
      obtain ⟨j',k'⟩ := a.turn uu k
      obtain ⟨i',h'⟩ := (b.branch u _).mpr ⟨rfl,(a.used k').1⟩
      exact ⟨i',_,h',k'⟩
    · obtain ⟨i',h'⟩ := b.turn e h
      exact ⟨i',_,h',a.reverse k⟩

theorem cubic (a : Routing G H f) (v : V) (hv : G.CubicAt v) : H.CubicAt (f v) := by
  choose φ h using fun i => (a.branch v (v,i)).mpr ⟨rfl,hv i⟩
  have hi : Function.Injective φ := by
    intro i j he
    exact congrArg Prod.snd (a.unique (he ▸ h i : a.arc (f v, φ j) (v,i)) (h j))
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hi j
  exact (a.used (h i)).1

end Routing

@[refl] theorem Top.refl (G : Graph V) : G.Top G := ⟨_,⟨Routing.idRouting G⟩⟩

theorem Top.trans (a : G.Top H) (b : H.Top K) : G.Top K := by
  obtain ⟨_,⟨x⟩⟩ := a
  obtain ⟨_,⟨y⟩⟩ := b
  exact ⟨_,⟨x.comp y⟩⟩

end Graph
end SCG
