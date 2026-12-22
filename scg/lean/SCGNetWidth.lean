import SCGNetSplit

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
variable {p t : Dart (X i)} {q : Dart d.Pt} {s : Set d.Pt}

/-- Charge the separation of an edge of a block either to that edge
itself, or to a crossing on the arm replacing it. -/
def Pays (d : Net L X) (i : I) (p : Dart (X i)) (q : Dart d.Pt) :=
  (d.Free (d.atD i p) ∧ q = d.atD i p) ∨
    ∃ l b, d.atD i p = d.foot l b ∧ d.Touch l q

theorem pay_free (u : d.Free (d.atD i p)) (e : d.atD i t = d.foot l b)
    (v : d.Touch l (d.atD i p)) : False := by
  have k : i = d.src l := congrArg (fun z : Dart d.Pt => d.home z.1) e
  rcases v with v|v
  · exact d.self _ (k ▸ (arm_at ..).mp v)
  rw [original u] at v
  exact d.self _ (k ▸ (arm_at ..).mp v)

theorem Pays.unique (u : d.Pays i p q) (v : d.Pays i t q)
    (a : (d.part i).Out (d.atV i ⁻¹' s) p) (z : (d.part i).Out (d.atV i ⁻¹' s) t) :
    p = t := by
  rcases u with ⟨u,rfl⟩|⟨l,b,e,k⟩ <;> rcases v with ⟨v,h⟩|⟨r,c,g,n⟩
  · exact d.dart_inj _ h
  · exact (pay_free u g n).elim
  · exact (pay_free v e (h ▸ k)).elim
  have h : i = d.src l := congrArg (fun z : Dart d.Pt => d.home z.1) e
  have m : i = d.src r := congrArg (fun z : Dart d.Pt => d.home z.1) g
  obtain rfl := k.same (h.symm.trans m) n
  by_cases eq : b = c
  · subst c
    exact d.dart_inj _ (e.trans g.symm)
  have eq : (!b) = c := by cases b <;> cases c <;> first | rfl | contradiction
  have ep := age e
  rw [eq] at ep
  have w : (d.part i).mate p = t := d.dart_inj _ (ep.trans g.symm)
  exact (a.2 (w.symm ▸ z.1 : ((d.part i).mate p).1 ∈ d.atV i ⁻¹' s)).elim

variable [Fintype I]

theorem pay_exists (h : (d.part i).Out (d.atV i ⁻¹' s) p) :
    ∃ q, d.graph.Out s q ∧ d.Pays i p q := by
  have x : (d.atD i p).1 ∈ s := h.1
  have y : (d.atD i ((d.part i).mate p)).1 ∉ s := h.2
  rcases d.by_core _ p with u|⟨l,b,e⟩
  · exact ⟨_,⟨x,by rwa [original u]⟩,Or.inl ⟨u,rfl⟩⟩
  rw [e] at x
  rw [age e] at y
  obtain ⟨q,g,v⟩ := d.split_side s l b x y
  exact ⟨q,g,Or.inr ⟨l,b,e,v⟩⟩

variable [Fintype L]

theorem width (d : Net L X) (s : Set d.Pt) (i : I) :
    (d.part i).width (d.atV i ⁻¹' s) ≤ d.graph.width s := by
  rw [← crossing_card,← crossing_card]
  choose f h k using fun p : (d.part i).Crossing (d.atV i ⁻¹' s) => pay_exists p.property
  let g : (d.part i).Crossing (d.atV i ⁻¹' s) → d.graph.Crossing s := fun p => ⟨f p,h p⟩
  apply Fintype.card_le_of_injective g
  intro p t e
  have eq : f p = f t := congrArg Subtype.val e
  have u := k p
  rw [eq] at u
  exact Subtype.ext (u.unique (k t) p.property t.property)

theorem strong (d : Net L X) (i : I) (x y : X i)
    (s : Set d.Pt) (hx : d.atV i x ∈ s) (hy : d.atV i y ∉ s) : 3 ≤ d.graph.width s :=
  ((d.linked i).side (s := d.atV i ⁻¹' s) (x := x) (y := y) hx hy).trans (d.width _ _)

theorem whole (h : d.graph.width s ≤ 2) (i : I) (x y : X i) :
    d.atV i x ∈ s ↔ d.atV i y ∈ s := by
  constructor
  · intro a
    exact by_contradiction fun k => (by decide : ¬3 ≤ 2) ((d.strong i x y s a k).trans h)
  · intro a
    exact by_contradiction fun k => (by decide : ¬3 ≤ 2) ((d.strong i y x s a k).trans h)

#print axioms width
#print axioms strong

end Net
end
end SCG.Graph
