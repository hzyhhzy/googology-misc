import SCGPattern

/-! Realising a finite socket pattern. -/
namespace SCG.Graph.Pattern
noncomputable section
open scoped Classical
variable {A V W : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X}
  {t s : Pattern A} {k : ℕ} {G : Graph V} {H : Graph W}

def Reserved (D : Kit X) (a : A) (p : X a) :=
  p ≠ D.up a ∧ ∀ k, D.openAt a k → p ≠ D.pin a k

structure Built (D : Kit X) (t : Pattern A) (G : Graph V) [Fintype V] where
  chart : Atlas G (Graphs D t)
  full : G.Full
  linked : G.Linked 3
  onto : ∀ i, Function.Surjective (chart.site i)
  rootFree : ∀ x, (∀ k, t.UsedAt k → x ≠ D.pin t.head k) → x ∈ chart.Core t.root
  kept : ∀ i x, Reserved D (t.label i) x → x ∈ chart.Core i
  child : ∀ i k j, t.Child i k j →
    chart.Adj i j (D.pin (t.label i) k) (D.up (t.label j))
  direction : ∀ i j, i ≠ j → chart.Towards i j (dirVertex D t i (t.dir i j))

namespace Built

theorem bulk [Fintype V] (b : Built D t G) (i) : Bulk (b.chart.Core i) :=
  (D.free (t.label i)).mono (b.kept i)

theorem flexible [Fintype V] (b : Built D t G) : b.chart.Flexible :=
  b.chart.flexible b.linked b.onto b.bulk

def atom (D : Kit X) (a : A) : Built D (Pattern.atom a) (D.part a) where
  chart := Atlas.single _ (D.full a) (fun x y => by
    obtain ⟨u,_,p,q⟩ := D.free a {x} {y} (Set.subsingleton_singleton) (Set.subsingleton_singleton)
    exact ⟨u,p,q⟩)
  full := D.full a
  linked := (D.cyclic a).linked (D.full a)
  onto _ := Function.surjective_id
  rootFree _ _ := fun _ p _ q => p.trans q.symm
  kept _ _ _ := fun _ p _ q => p.trans q.symm
  child _ _ _ h := (show False from h).elim
  direction _ _ n := (n rfl).elim

open Splice
variable [Fintype V] [Fintype W] {v : V} {w : W}

def joined (b : Built D t G) (c : Built D s H)
    (nv : b.chart.Owns t.root v) (nw : c.chart.Owns s.root w) (k : ℕ) :
    Atlas (graph v w b.full c.full) (Graphs D (add t k s)) := by
  let d := assemble b.full c.full nv nw
  let site : ∀ i : (add t k s).Pos, Space v w → X ((add t k s).label i) := fun i =>
    match (i : t.Pos ⊕ s.Pos) with
    | .inl x => b.chart.site x ∘ left v w
    | .inr y => c.chart.site y ∘ right v w
  refine ⟨Sum.inl t.root,site,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact d.part (.inl i)
    exact d.part (.inr j)
  · rintro (i|j)
    · exact d.third (.inl i)
    exact d.third (.inr j)
  · rintro (i|j) x l
    · obtain ⟨m,y,g⟩ := d.edge (.inl i) x l
      cases m with
      | inl a => exact ⟨Sum.inl a,y,g⟩
      | inr a => exact ⟨Sum.inr a,y,g⟩
    obtain ⟨m,y,g⟩ := d.edge (.inr j) x l
    cases m with
    | inl a => exact ⟨Sum.inl a,y,g⟩
    | inr a => exact ⟨Sum.inr a,y,g⟩
  · rintro (i|i) (j|j) ne
    · exact d.apart (.inl i) (.inl j) ne
    · exact d.apart (.inl i) (.inr j) ne
    · exact d.apart (.inr i) (.inl j) ne
    exact d.apart (.inr i) (.inr j) ne

def plug (b : Built D t G) (c : Built D s H)
    (h : D.openAt t.head k) (nv : b.chart.Owns t.root v) (nw : c.chart.Owns s.root w)
    (ev : b.chart.site t.root v = D.pin t.head k) (ew : c.chart.site s.root w = D.up s.head) :
    Built D (add t k s) (graph v w b.full c.full) where
  chart := joined b c nv nw k
  full := Splice.full v w b.full c.full
  linked := Splice.linked v w b.full c.full b.linked c.linked
  onto := by
    rintro (i|j)
    · exact (b.onto i).comp (ontoL v w c.full)
    exact (c.onto j).comp (ontoR v w b.full)
  rootFree := by
    intro x u
    refine special (d := b.chart) (i := t.root) (left v w) v (@onlyL _ _ v w) x
      (b.rootFree x (fun l hl => u l (Or.inr hl))) ?_
    exact fun f => u k (Or.inl rfl) (f.symm.trans ev)
  kept := by
    rintro (i|j) x hx
    · have m := b.kept i x hx
      refine special (d := b.chart) (i := i) (left v w) v (@onlyL _ _ v w) x m ?_
      intro f
      have r : b.chart.Owns i v := by unfold Atlas.Owns; rw [f]; exact m
      obtain rfl := nv.unique r
      exact hx.2 _ h (f.symm.trans ev)
    · have m := c.kept j x hx
      refine special (d := c.chart) (i := j) (right v w) w (@onlyR _ _ v w) x m ?_
      intro f
      have r : c.chart.Owns j w := by unfold Atlas.Owns; rw [f]; exact m
      obtain rfl := nw.unique r
      exact hx.1 (f.symm.trans ew)
  child := by
    rintro (x|x) l (y|y) d
    · exact fun z => b.child x l y d (left v w z)
    · obtain ⟨rfl,rfl,rfl⟩ := d
      intro z
      have eq := collapse nv nw z
      rw [ev,ew] at eq
      exact eq
    · exact (show False from d).elim
    exact fun z => c.child x l y d (right v w z)
  direction := by
    rintro (x|x) (y|y) ne
    · obtain ⟨z,r⟩ := b.direction x y (fun e => ne (congrArg Sum.inl e))
      exact ⟨z,fun a => r (left v w a)⟩
    · have eq : b.chart.site x v =
          dirVertex D t x (if x = t.root then some k else none) := by
        by_cases e : x = t.root
        · subst x
          rw [if_pos rfl]
          exact ev
        rw [if_neg e]
        obtain ⟨z,r⟩ := b.direction x t.root e
        rw [dir_root] at r
        rcases r v with r|m
        · exact r
        have blocking : b.chart.Towards t.root x z := ⟨_,fun v => (r v).symm⟩
        exact (blocking.noncore (m ▸ (show b.chart.site t.root v ∈ b.chart.Core t.root from nv))).elim
      refine ⟨c.chart.site y w,?_⟩
      rintro (a|a)
      · exact Or.inr rfl
      exact Or.inl eq
    · have eq : c.chart.site x w = D.up (s.label x) := by
        by_cases e : x = s.root
        · subst x; exact ew
        obtain ⟨z,r⟩ := c.direction x s.root e
        rw [dir_root] at r
        rcases r w with r|m
        · exact r
        have blocking : c.chart.Towards s.root x z := ⟨_,fun w => (r w).symm⟩
        exact (blocking.noncore (m ▸ (show c.chart.site s.root w ∈ c.chart.Core s.root from nw))).elim
      refine ⟨b.chart.site y v,?_⟩
      rintro (a|a)
      · exact Or.inl eq
      exact Or.inr rfl
    obtain ⟨z,r⟩ := c.direction x y (fun e => ne (congrArg Sum.inr e))
    exact ⟨z,fun a => r (right v w a)⟩

theorem make (h : Good D t) : ∃ (U : Type) (_inst : Fintype U) (M : Graph U),
    Nonempty (Built D t M) := by
  induction t with
  | atom a => exact ⟨_,_,_,⟨atom D a⟩⟩
  | add t k s it is' =>
    obtain ⟨V,tv,G,⟨b⟩⟩ := it h.1
    obtain ⟨W,tw,H,⟨c⟩⟩ := is' h.2.1
    obtain ⟨v,ev⟩ := b.onto t.root (D.pin t.head k)
    obtain ⟨w,ew⟩ := c.onto s.root (D.up s.head)
    have nv : b.chart.Owns t.root v := by
      unfold Atlas.Owns
      rw [ev]
      apply b.rootFree
      intro l hl e
      exact h.2.2.2 ((D.distinguish _ k l h.2.2.1 (h.1.used hl) e).symm ▸ hl)
    have nw : c.chart.Owns s.root w := by
      unfold Atlas.Owns
      rw [ew]
      exact c.rootFree _ (fun l hl => (D.separate _ _ (h.2.1.used hl)).symm)
    exact ⟨_,_,_,⟨plug b c h.2.2.1 nv nw ev ew⟩⟩

#print axioms make

end Built
end
end SCG.Graph.Pattern
