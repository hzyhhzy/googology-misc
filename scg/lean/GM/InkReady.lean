import GM.InkOffer
import GM.InkMatch

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open Set SCG.Graph
namespace Ink
variable {X Z : Set (CutNode p)} {n : ℕ}

open Paint.Pivot Spin Cells
variable {K : ℕ}

abbrev Num (x : LargeCore p) (i : x.index) :=
  Number x.parent.host.graph (zoneOf x.parent.side x.plan.tag i)

def allows (x : LargeCore p) {i : x.index} (a : Num x i) :=
  a.Fits x.parent.trace.num

def pair (x : LargeCore p) {i : x.index} (a : Num x i) :=
  ∃ u : Spin, Flip u ∧ allows x (spin u a)

def changeable (x : LargeCore p) (i : x.index) :=
  ∃ a : Num x i, allows x a ∧ pair x a

def rigid (x : LargeCore p) := {i : x.index | ¬ changeable x i}

theorem prefer (x : LargeCore p) :
    ∃ d : x.Display, ∀ i, changeable x i → pair x (d.leg i) := by
  have pick (i : x.index) :
      ∃ a : Num x i, allows x a ∧ (changeable x i → pair x a) := by
    by_cases b : changeable x i
    · obtain ⟨a,c,d⟩ := b
      exact ⟨_,c,fun _ => d⟩
    exact ⟨_,x.original.allowed i,fun e => (b e).elim⟩
  choose L c d using pick
  exact ⟨⟨L,c⟩,d⟩

theorem extra (h : (active Y).on s x) (d : x.Display) (i : x.index)
    (w : pair x (d.leg i)) : (supply Y).on s ((patch d.adjust).φ (key (some i))) := by
  apply (congrArg ((supply Y).on s) ((plate d.adjust).label_key (some i))).mpr
  obtain ⟨u,z,k⟩ := w
  apply supply_at (v := d.adjust.plan.child i)
  refine ⟨d.inside h i,u,z,?_⟩
  let c : CutNode.Plan x.parent := d.adjust.plan
  let a := spin u (d.leg i)
  have e : (CutNode.layers p).edge x.parent (turn u (d.adjust.plan.child i)) :=
    ⟨c.div.drops i,fun _ l _ g =>
      ((c.keep i).replaced (x.child_width i) (n := a) k).toNum l g⟩
  exact h _ e (x.child_level i)

theorem pick_labels (h : (active Y).on s x) (b : (rigid x).ncard ≤ K) :
    ∃ d : x.Display, Ready (supply Y) (K+1) s d.adjust := by
  obtain ⟨d,c⟩ := prefer x
  let f (i : x.index) := key (some i)
  let Hot := f '' {i | changeable x i}
  refine ⟨d,Hot,?_,?_⟩
  · have v : (patch d.adjust).G.edgeSet \ Hot ⊆ f '' rigid x ∪ {none} := by
      rintro _ ⟨⟨_|i,rfl⟩,g⟩
      · exact Or.inr rfl
      exact Or.inl ⟨i,fun m => g ⟨i,m,rfl⟩,rfl⟩
    have w : (f '' rigid x ∪ {none}).Finite :=
      ((rigid x).toFinite.image _).union (finite_singleton none)
    exact (ncard_le_ncard v w).trans ((ncard_union_le ..).trans (Nat.add_le_add
      ((ncard_image_le (rigid x).toFinite).trans b) (ncard_singleton _).le))
  rintro _ ⟨i,m,rfl⟩
  exact extra h d i (c _ m)

def prepared (Y : Family P (CutNode p)) (K : ℕ) : Family P (LargeCore p) where
  on s x := (active Y).on s x ∧ Ready (supply Y) (K+1) s x
  grow := by
    rintro s t x l ⟨h,E,n,g⟩
    exact ⟨(active Y).grow l h,E,n,fun e v => (supply Y).grow l (g e v)⟩

/-- No quantitative loss from recovering an arbitrary simultaneously
reordered model. The root accounts for exactly one further exception. -/
theorem flexible (z : j ≤ 3) (e : Light Y CutNode.rel) (K : ℕ) :
    Fixed ((active Y).subset (fun x => (rigid x).ncard ≤ K)) relates := by
  have a := Cells.price (D := prepared Y K) (K := K+1) (offer z e)
    (fun _ _ h k _ => told h.1 k) (fun _ _ h => h.2)
  refine a.represent (fun x v => ∃ d : x.Display, v = d.adjust) ?_ ?_
  · rintro s x ⟨h,k⟩
    obtain ⟨d,v⟩ := pick_labels h k
    exact ⟨_,⟨d.active_adjust h,v⟩,d,rfl⟩
  rintro x y _ _ ⟨d,rfl⟩ ⟨c,rfl⟩ b
  exact d.recover (exchange b)

#print axioms flexible

end Ink

end
end SCG.GMT
