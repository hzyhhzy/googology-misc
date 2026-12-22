import SCGDesign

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
variable (b : ∀ c, Built D (B.body c) (G c))

def gate (l : T.Half x) : Gate (G (source l).1) :=
  (b _).edge B.mark (B.port l) (B.port_tag l)

def point (p : Σ i : T.Pos x, (B.body i.1).Pos) (h : tag ((B.body p.1.1).label p.2)) (u : Bool) :
    Σ i : T.Pos x, Q i.1 :=
  ⟨p.1,((b _).edge B.mark p.2 h).pin u⟩

theorem distinct {p r : Σ i : T.Pos x, (B.body i.1).Pos}
    {hp : tag ((B.body p.1.1).label p.2)} {hr : tag ((B.body r.1.1).label r.2)}
    {u v : Bool} (e : point b p hp u = point b r hr v) : p = r ∧ u = v := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,m⟩ := r
  have g : i = k := congrArg Sigma.fst e
  subst k
  have d : ((b i.1).edge B.mark j hp).pin u = ((b i.1).edge B.mark m hr).pin v :=
    eq_of_heq (Sigma.mk.inj e).2
  have t := (b i.1).own_pin B.mark j hp u
  rw [d] at t
  have eq := t.unique ((b i.1).own_pin B.mark m hr v)
  subst m
  exact ⟨rfl,Gate.injective (b i.1).full _ d⟩

theorem disjoint {l r : T.Half x} {u v : Bool}
    (e : (⟨source l,((gate b l).dart u).1⟩ : Σ i : T.Pos x, Q i.1) =
      ⟨source r,((gate b r).dart v).1⟩) : l = r ∧ u = v := by
  simp only [Gate.start] at e
  have k := distinct b (p := B.address l) (r := B.address r)
    (hp := B.port_tag l) (hr := B.port_tag r) (u := u) (v := v) e
  exact ⟨B.address_inj _ k.1,k.2⟩

def net (x : C) : Net (T.Half x) (fun i : T.Pos x => Q i.1) where
  toAxis := T.axis x
  part i := G i.1
  reg i := (b i.1).full
  linked i := (b i.1).linked
  witness i := ((b i.1).edge B.mark (B.body i.1).root (B.head _)).pin false
  thin := slim
  thin_rev _ := Iff.rfl
  leg l := (gate b l).dart
  turn l u := (gate b l).turn u
  separate := disjoint b

variable {b} {f : (net b x).Pt → (net b y).Pt} {p : T.Pos x → T.Pos y}

theorem free_other (l : T.Half x) (u : Bool) {q : Dart (net b x).Pt}
    (e : q.1 = ((net b x).foot l u).1) (ne : q ≠ (net b x).foot l u) :
    (net b x).Free q := by
  intro r v g
  subst q
  obtain ⟨rfl,rfl⟩ := Net.foot_inj e
  exact ne rfl

theorem socket {l : T.Half x} {r : T.Half y}
    (h : (net b x).Move (net b y) f p) (d : p (source l) = source r)
    (eq : slim l ↔ slim r)
    (k : ∀ g : Q (source l).1 → Q (source r).1,
      (∀ z, f ((net b x).atV (source l) z) = (net b y).atV (source r) (g z)) →
      Gate.Held (gate b l) (gate b r) g) :
    (net b x).Socket (net b y) f l r := by
  obtain ⟨g,hg⟩ : ∃ g : Q (source l).1 → Q (source r).1,
      ∀ z, f ((net b x).atV (source l) z) = (net b y).atV (source r) (g z) := by
    have gen (i : T.Pos y) (e : p (source l) = i) :
        ∃ g : Q (source l).1 → Q i.1,
          ∀ z, f ((net b x).atV (source l) z) = (net b y).atV i (g z) := by
      subst i
      exact ⟨_,h.eq (source l)⟩
    exact gen _ d
  have j := k g hg
  refine ⟨eq,?_,?_⟩
  · intro c
    obtain ⟨u,a⟩ := j.ends c
    refine ⟨u,?_⟩
    change f ((net b x).atV (source l) ((gate b l).dart u).1) =
      (net b y).atV (source r) ((gate b r).dart c).1
    rw [hg,Gate.start,Gate.start,a]
  · intro c q e n
    have m := free_other r c e n
    let t : Dart (Q (source r).1) := (((gate b r).dart c).1,q.2)
    have et : q = (net b y).atD (source r) t := Prod.ext e rfl
    rw [et] at m ⊢
    rw [Net.original m]
    have w : (G (source r).1).Adj ((gate b r).pin c) ((G (source r).1).mate t).1 :=
      ⟨q.2,by unfold t; rw [Gate.start]⟩
    obtain ⟨z,hz⟩ := j.neighbours c _ w
    exact ⟨z,(congrArg ((net b y).atV (source r)) hz.symm).trans (hg _).symm⟩

#print axioms net
#print axioms socket

end Design

end Unfolding
end
end SCG.Graph
