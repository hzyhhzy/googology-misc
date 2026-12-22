import SCGDesignNet

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {C : Type} {E : C → Type} [∀ c, Fintype (E c)]
namespace Unfolding
variable {T : Unfolding E} {x y z : C}
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X} {tag : A → Prop}
open Pattern
namespace Design
variable {B : Design T D tag} {Q : C → Type} [∀ c, Fintype (Q c)] {G : ∀ c, Graph (Q c)}
variable {b : ∀ c, Built D (B.body c) (G c)}
  {f : (net b x).Pt → (net b y).Pt} {p : T.Pos x → T.Pos y}
  {R : C → C → Prop}

abbrev atBody (b : ∀ c, Built D (B.body c) (G c)) (f : (net b x).Pt → (net b y).Pt)
    (p : T.Pos x → T.Pos y) (i : T.Pos x) : Q i.1 → Q (p i).1 :=
  (net b x).image (net b y) f p i

theorem slot_socket (h : (net b x).Move (net b y) f p)
    (i : T.Pos x) {g : (B.body i.1).Pos → (B.body (p i).1).Pos}
    (u : Atlas.Placement (b i.1).chart (b (p i).1).chart (atBody b f p i) g)
    (a : Routing (G i.1) (G (p i).1) (atBody b f p i))
    {r : E i.1} {s : E (p i).1} (e : g (B.slot i.1 r) = B.slot (p i).1 s)
    (w : T.thin (T.next i.1 r) ↔ T.thin (T.next (p i).1 s)) :
    (net b x).Socket (net b y) f (down i r) (down (p i) s) := by
  apply socket (l := down i r) (r := down (p i) s) h rfl w
  intro z hz
  have eq : z = atBody b f p i := funext fun v => (net b y).at_inj (p i)
    ((hz v).symm.trans (h.eq i v))
  subst z
  have m (t : (B.body (p i).1).Pos) (k : g (B.slot i.1 r) = t)
      (l : tag ((B.body (p i).1).label t)) :
      Gate.Held (gate b (down i r)) ((b (p i).1).edge B.mark t l) (atBody b f p i) := by
    subst t
    exact (b _).move_edge (b _) B.mark a u _ (B.plug _ _) l
  exact m _ e (B.plug _ _)

theorem after (h : (net b x).Move (net b y) f p)
    (a : Routing (net b x).graph (net b y).graph f)
    {i : T.Pos x} {r : E i.1} {s : E (p i).1}
    (k : (net b x).Socket (net b y) f (down i r) (down (p i) s)) :
    T.Jump (T.thin (T.next i.1 r)) (T.next (p i).1 s) (p (child i r)).1 := by
  have m : Below (child (p i) s) (p (child i r)) := h.direction a k
  apply m.jump
  intro j t l v w
  have z : ¬ Below (child j t) (p i) := fun e => l (.step e s)
  exact h.gap a (l := down i r) (m := down j t) z v w

theorem on_occurrence (w : B.Reads R) (h : (net b x).Move (net b y) f p)
    (a : Routing (net b x).graph (net b y).graph f) (i : T.Pos x) :
    R i.1 (p i).1 := by
  have u := h.on_part a i
  obtain ⟨g,m,v⟩ := (b i.1).placement (b (p i).1) u
  apply w.block _ _ g v
  intro r s e k
  have j := slot_socket h i m u e k
  exact w.skip _ _ _ (on_occurrence w h a (child i r)) (after h a j) k
termination_by T.rank i.1
decreasing_by exact T.decrease _ _

theorem reflect (w : B.Reads R) (u : T.thin x) (v : T.thin y)
    (a : (net b x).graph.Top (net b y).graph) : R x y := by
  obtain ⟨f,⟨r⟩⟩ := a
  obtain ⟨p,h⟩ := Net.move r
  have e : R x (p (T.start x)).1 := on_occurrence w h r (T.start x)
  exact w.skip _ _ _ e ((Below.from_root _).jump (fun _ _ _ _ _ => u))
    (iff_of_true u v)

theorem realize (w : B.Reads R) : ∃ g : C → Code, ∀ x y, T.thin x → T.thin y →
    subcubic (g x) (g y) → R x y := by
  choose V vt H good using fun c => Built.make (B.valid c)
  letI : ∀ c, Fintype (V c) := vt
  let b (c) := (good c).some
  exact ⟨fun x => code (net b x).graph,fun _ _ u v g =>
    reflect (b := b) w u v ((code_iff _ _).mp g)⟩

#print axioms on_occurrence
#print axioms realize

end Design

end Unfolding
end
end SCG.Graph
