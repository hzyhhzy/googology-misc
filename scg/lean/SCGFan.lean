import SCGAugment

/-! Resolving a unit flow in a cubic graph into the three arms of a fan. -/
namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V : Type} {G : Graph V} {x v : V} {s : Set V} {p q r t : Dart V}

theorem sum_slots (u : Slot → ℤ) : ∑ i, u i = u 0 + u 1 + u 2 := by
  have e : (univ : Finset Slot) = {0,1,2} := by decide
  rw [e,sum_insert (by decide),sum_insert (by decide),sum_singleton,add_assoc]

theorem slot_cases : ∀ i : Slot, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem Flow.div_slots (a : Flow G) (v : V) : a.div v = a.u (v,0) + a.u (v,1) + a.u (v,2) :=
  sum_slots _

theorem Flow.three (a : Flow G) (h : a.div v = 3) (i : Slot) : a.u (v,i) = 1 := by
  rw [div_slots] at h
  have l := a.cap (v,0)
  have m := a.cap (v,1)
  have n := a.cap (v,2)
  rcases slot_cases i with rfl|rfl|rfl <;> omega

theorem Flow.single (a : Flow G) (h : a.div v = 0) (i j : Slot)
    (e : a.u (v,i) = a.u (v,j)) (n : a.u (v,i) ≠ 0) : i = j := by
  rw [div_slots] at h
  have l := a.cap (v,0)
  have m := a.cap (v,1)
  have r := a.cap (v,2)
  have u := a.lower (v,0)
  have b := a.lower (v,1)
  have w := a.lower (v,2)
  rcases slot_cases i with rfl|rfl|rfl <;> rcases slot_cases j with rfl|rfl|rfl <;>
    first | rfl | omega

theorem Flow.negative (a : Flow G) (h : a.div v = 0) (i : Slot) (e : a.u (v,i) = 1) :
    ∃ j, a.u (v,j) = -1 := by
  rw [div_slots] at h
  by_contra! no
  have l := a.lower (v,0)
  have m := a.lower (v,1)
  have n := a.lower (v,2)
  have n0 := no 0
  have n1 := no 1
  have n2 := no 2
  rcases slot_cases i with rfl|rfl|rfl <;> omega

structure Fan (G : Graph V) (s : Set V) (x : V) extends Flow G where
  start : x ∈ s
  root : ∀ i, u (x,i) = 1
  exits : ∀ q, G.Out s q → u q = 1
  other : ∀ v, v ∈ s → v ≠ x → toFlow.div v = 0

theorem Linked.fan [Fintype V] (l : G.Linked 3) (hx : x ∈ s) {y : V} (hy : y ∉ s)
    (h : G.width s ≤ 3) : Nonempty (Fan G s x) := by
  obtain ⟨a,t⟩ := l.send x y
  have ne : x ≠ y := fun e => hy (e ▸ hx)
  exact ⟨⟨a,hx,a.three (by simp [t x,ne]),fun _ k => t.tight hx hy h k,
    fun v hv d => by
      have k : v ≠ y := fun e => hy (e ▸ hv)
      simp [t v,d,k]⟩⟩

namespace Fan
variable {a : Fan G s x}

theorem internal (a : Fan G s x) (h : a.u p = -1) (hs : p.1 ∈ s) :
    p.1 ≠ x ∧ (G.mate p).1 ∈ s := by
  have l : a.u p ≠ 1 := by omega
  constructor
  · rcases p with ⟨v,i⟩
    rintro (e : v = x)
    subst v
    exact l (a.root _)
  · exact not_not.mp (fun bad => l (a.exits _ ⟨hs,bad⟩))

theorem same (a : Fan G s x) (hp : p.1 ∈ s) (hv : p.1 ≠ x) (e : p.1 = q.1)
    (u : a.u p = a.u q) (n : a.u p ≠ 0) : p = q := by
  rcases p with ⟨v,i⟩
  rcases q with ⟨w,j⟩
  obtain rfl : v = w := e
  exact Prod.ext rfl (a.toFlow.single (a.other _ hp hv) i j u n)

inductive Lead (a : Fan G s x) : Dart V → Dart V → Prop
  | out {q : Dart V} : G.Out s q → Lead a q q
  | step {p q r : Dart V} : p.1 ∈ s → a.u p = 1 → (G.mate p).1 = q.1 →
      Lead a q r → Lead a p r

namespace Lead
theorem src (h : a.Lead p r) : p.1 ∈ s := by cases h with
  | out b => exact b.1
  | step m => exact m

theorem pos (h : a.Lead p r) : a.u p = 1 := by cases h with
  | out b => exact a.exits _ b
  | step _ m => exact m

theorem dest (h : a.Lead p r) : G.Out s r := by
  induction h with
  | out b => exact b
  | step _ _ _ _ ih => exact ih

theorem through (h : a.Lead p r) (h' : (G.mate p).1 ∈ s) :
    ∃ q, q.1 = (G.mate p).1 ∧ a.Lead q r := by
  cases h with
  | out k => exact (k.2 h').elim
  | step _ _ e k => exact ⟨_,e.symm,k⟩

theorem ends (h : a.Lead p r) (h' : (G.mate p).1 ∉ s) : r = p := by
  cases h with
  | out => rfl
  | step _ _ e k => exact (h' (e.symm ▸ k.src)).elim

theorem unique (h : a.Lead p r) (k : a.Lead p t) : r = t := by
  induction h with
  | out m => exact (k.ends m.2).symm
  | @step p q r _ up eq h ih =>
    have g : (G.mate p).1 ∈ s := eq.symm ▸ h.src
    have d := (a.internal (by rw [a.toFlow.flip,up]) g).1
    obtain ⟨w,u,v⟩ := k.through g
    obtain rfl := a.same h.src (eq ▸ d) (eq.symm.trans u.symm)
      (h.pos.trans v.pos.symm) (by rw [h.pos]; decide)
    exact ih v

theorem prev (h : a.Lead p r) (ne : p.1 ≠ x) :
    ∃ q, a.Lead q r ∧ (G.mate q).1 = p.1 := by
  rcases p with ⟨w,i⟩
  obtain ⟨j,n⟩ := a.toFlow.negative (a.other w h.src ne) i h.pos
  have m := (a.internal n h.src).2
  have k : a.u (G.mate (w,j)) = 1 := by rw [a.toFlow.flip,n]; decide
  exact ⟨_,.step m k (by simp) h,by simp⟩

end Lead

theorem from_root [Finite V] (a : Fan G s x) (b : G.Out s t) :
    ∃ i, a.Lead (x,i) t := by
  by_contra! no
  let S := {q : Dart V // a.Lead q t}
  have ne (q : S) : q.val.1 ≠ x := by
    rintro e
    rcases q with ⟨⟨w,i⟩,h⟩
    change w = x at e
    subst w
    exact no i h
  choose v hv eq using fun q : S => q.property.prev (ne q)
  let f : S → S := fun q => ⟨v q,hv q⟩
  have inj : Function.Injective f := by
    intro q r e
    have eg : v q = v r := congrArg Subtype.val e
    have k := (eq q).symm.trans ((congrArg (fun d => (G.mate d).1) eg).trans (eq r))
    exact Subtype.ext (a.same q.property.src (ne q) k
      (q.property.pos.trans r.property.pos.symm) (by rw [q.property.pos]; decide))
  obtain ⟨u,he⟩ := Finite.surjective_of_injective inj ⟨t,.out b⟩
  have m : v u = t := congrArg Subtype.val he
  have k := eq u
  rw [m] at k
  exact b.2 (k.symm ▸ u.property.src)

end Fan
#print axioms Fan.from_root
end
end SCG.Graph
