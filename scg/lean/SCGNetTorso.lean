import SCGNetArm

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
variable {p r' : Dart (X i)} {q u : Dart d.Pt}

def Moving (d : Net L X) (i : I) (q : Dart d.Pt) : Prop :=
  d.chart i (d.graph.mate q).1 ≠ d.chart i q.1

@[simp] theorem moving_mate (d : Net L X) (i : I) (q : Dart d.Pt) :
    d.Moving i (d.graph.mate q) ↔ d.Moving i q := by simp [Moving,ne_comm]

theorem stays (d : Net L X) (l : L) : ¬d.Moving (d.src l) (d.foot l false) := by
  intro h
  exact h ((chart_arm (d.inner l false)).trans (d.chart_at _ _).symm)

theorem locate {q : Dart d.Pt} (m : d.Moving i q) :
    (∃ p, q = d.atD i p) ∨ (∃ p, d.graph.mate q = d.atD i p) := by
  rcases d.region i q.1 with ⟨x,e⟩|⟨l,rfl,h⟩
  · exact Or.inl ⟨(x,q.2),Prod.ext e rfl⟩
  have z : (d.graph.mate q).1 ∉ d.arm l :=
    fun k => m ((chart_arm k).trans (chart_arm h).symm)
  obtain ⟨b,e⟩ := leaving_arm (q := d.graph.mate q) (d := d) (l := l)
    ⟨z,by rw [flip_flip]; exact not_not.mpr h⟩
  exact Or.inr ⟨d.leg l b,e⟩

theorem age {p : Dart (X i)} (e : d.atD i p = d.foot l b) :
    d.atD i ((d.part i).mate p) = d.foot l (!b) :=
  (congrArg d.old e).trans (d.old_foot l b)

theorem end_chart (m : d.Moving i (d.atD i p)) :
    d.chart i (d.graph.mate (d.atD i p)).1 = ((d.part i).mate p).1 := by
  rcases d.by_core _ p with h|⟨l,b,e⟩
  · rw [original h]
    exact d.chart_at _ _
  have u : i = d.src l := congrArg (fun z : Dart d.Pt => d.home z.1) e
  subst i
  obtain rfl := d.dart_inj _ (show d.atD _ p = d.atD _ (d.leg l b) from e)
  cases b
  · exact (d.stays l m).elim
  rw [d.turn]
  exact chart_arm (d.inner l true)

theorem both {p t : Dart (X i)} (e : d.graph.mate (d.atD i p) = d.atD i t) :
    (d.part i).mate p = t := by
  rcases d.by_core _ p with h|⟨l,b,g⟩
  · rw [original h] at e
    exact d.dart_inj _ e
  have u : i = d.src l := congrArg (fun z : Dart d.Pt => d.home z.1) g
  subst i
  rw [g] at e
  have k := d.inner l b
  rw [e] at k
  exact (d.self _ ((arm_at ..).mp k)).elim

theorem one_way (m : d.Moving i (d.atD i p))
    (n : d.Moving i (d.atD i ((d.part i).mate p))) :
    d.graph.mate (d.atD i p) = d.atD i ((d.part i).mate p) := by
  rcases d.by_core _ p with h|⟨l,b,e⟩
  · exact original h
  have u : i = d.src l := congrArg (fun z : Dart d.Pt => d.home z.1) e
  subst i
  rw [age e] at n
  rw [e] at m
  cases b
  · exact (d.stays l m).elim
  exact (d.stays l n).elim

def Wire (d : Net L X) (i : I) (q : Dart d.Pt) (p : Dart (X i)) :=
  d.Moving i q ∧ (q = d.atD i p ∨ d.graph.mate q = d.atD i ((d.part i).mate p))

theorem Wire.rev (w : d.Wire i q p) :
    d.Wire i (d.graph.mate q) ((d.part i).mate p) :=
  ⟨(moving_mate ..).mpr w.1,w.2.symm.imp_right fun e => by rwa [flip_flip,flip_flip]⟩

theorem Wire.base (w : d.Wire i q p) : d.chart i q.1 = p.1 := by
  rcases w.2 with e|e
  · rw [e]
    exact d.chart_at _ _
  have h := w.rev.1
  rw [e] at h
  have u := end_chart h
  rwa [← e,flip_flip,flip_flip] at u

theorem Wire.same (w : d.Wire i q p) (y : d.Wire i q r') : p = r' := by
  rcases w.2 with h|h <;> rcases y.2 with k|k
  · exact d.dart_inj _ (h.symm.trans k)
  · rw [h] at k
    exact (d.part i).flip.injective (both k)
  · rw [k] at h
    exact (d.part i).flip.injective (both h).symm
  exact (d.part i).flip.injective (d.dart_inj _ (h.symm.trans k))

theorem Wire.unique (w : d.Wire i q p) (y : d.Wire i u p) : q = u := by
  have a := w.1
  have z := y.1
  rcases w.2 with h|h <;> rcases y.2 with k|k
  · exact h.trans k.symm
  · subst q
    rw [← moving_mate,k] at z
    exact d.graph.flip.injective ((one_way a z).trans k.symm)
  · subst u
    rw [← moving_mate,h] at a
    exact d.graph.flip.injective (h.trans (one_way z a).symm)
  exact d.graph.flip.injective (h.trans k.symm)

def torso (d : Net L X) (i : I) : Torso d.graph (d.part i) (d.chart i) where
  wire := d.Wire i
  out := by
    intro q p h
    exact ⟨h.base,fun e => h.1 ((mem_fiber.mp e).trans h.base.symm)⟩
  used := fun _ => (d.reg _).used _
  same := Wire.same
  unique := Wire.unique
  cover := by
    intro x q h
    have e : d.chart i q.1 = x := h.1
    subst x
    have m : d.Moving i q := h.2
    have k : ∃ p, d.Wire i q p := by
      rcases locate m with ⟨p,l⟩|⟨p,l⟩
      · exact ⟨p,m,Or.inl l⟩
      exact ⟨(d.part i).mate p,m,Or.inr (by rwa [flip_flip])⟩
    obtain ⟨p,g⟩ := k
    exact ⟨p.2,by rw [g.base]; exact g⟩
  reverse := Wire.rev

#print axioms torso

end Net
end
end SCG.Graph
