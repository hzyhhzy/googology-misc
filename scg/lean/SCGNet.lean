import SCGAxis

/-! A tree of full cubic graph blocks, assembled by two kinds of links.
A thick link pairs the ends of two deleted edges. A thin link inserts a
midpoint on each edge and joins those midpoints by a bridge. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]

structure Net (L : Type) {I : Type} (X : I → Type) [∀ i, Fintype (X i)]
    extends Axis I L where
  part : ∀ i, Graph (X i)
  reg : ∀ i, (part i).Full
  linked : ∀ i, (part i).Linked 3
  witness : ∀ i, X i
  thin : L → Prop
  thin_rev : ∀ l, thin (rev l) ↔ thin l
  leg : ∀ l, Bool → Dart (X (src l))
  turn : ∀ l b, (part (src l)).mate (leg l b) = leg l (!b)
  separate : ∀ {l r b c}, (⟨src l,(leg l b).1⟩ : Sigma X) = ⟨src r,(leg r c).1⟩ → l = r ∧ b = c

namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
abbrev Mid (d : Net L X) := {l // d.thin l}
abbrev Pt (d : Net L X) := Sigma X ⊕ d.Mid

def mateMid (d : Net L X) (a : d.Mid) : d.Mid :=
  ⟨d.rev a.val,(d.thin_rev _).mpr a.property⟩

@[simp] theorem mate_mid_mid (a : d.Mid) : d.mateMid (d.mateMid a) = a :=
  Subtype.ext (d.inv _)

def atV (d : Net L X) (i : I) (x : X i) : d.Pt := Sum.inl ⟨i,x⟩
def atD (d : Net L X) (i : I) (p : Dart (X i)) : Dart d.Pt := (d.atV i p.1,p.2)
def mid (d : Net L X) (m : d.Mid) : d.Pt := Sum.inr m
def home (d : Net L X) : d.Pt → I
  | .inl v => v.fst
  | .inr m => d.src m.val

@[simp] theorem at_index (d : Net L X) (i : I) (x : X i) : d.home (d.atV i x) = i := rfl
@[simp] theorem mid_index (m : d.Mid) : d.home (d.mid m) = d.src m.val := rfl
@[simp] theorem atD_fst (d : Net L X) (i : I) (p : Dart (X i)) :
    (d.atD i p).1 = d.atV i p.1 := rfl

theorem at_inj (d : Net L X) (i : I) : Function.Injective (d.atV i) := by
  intro x y e
  exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2

theorem dart_inj (d : Net L X) (i : I) : Function.Injective (d.atD i) :=
  fun _ _ h => Prod.ext (d.at_inj i (congrArg Prod.fst h)) (congrArg (fun z : Dart d.Pt => z.2) h)

def foot (d : Net L X) (l : L) (b : Bool) := d.atD (d.src l) (d.leg l b)

@[simp] theorem foot_at (d : Net L X) (l : L) (b : Bool) :
    d.home (d.foot l b).1 = d.src l := rfl

theorem foot_inj (e : (d.foot l b).1 = (d.foot r c).1) : l = r ∧ b = c :=
  d.separate (Sum.inl.inj e)

def old (d : Net L X) : Dart d.Pt → Dart d.Pt
  | (.inl ⟨i,x⟩,k) => d.atD i ((d.part i).mate (x,k))
  | (.inr m,k) => (.inr m,k)

@[simp] theorem old_at (d : Net L X) (i : I) (p : Dart (X i)) :
    d.old (d.atD i p) = d.atD i ((d.part i).mate p) := rfl
@[simp] theorem old_foot (d : Net L X) (l : L) (b : Bool) :
    d.old (d.foot l b) = d.foot l (!b) := by simp [foot,d.turn]

def Free (d : Net L X) (p : Dart d.Pt) : Prop := ∀ l b, p ≠ d.foot l b

theorem Free.opposite {p : Dart d.Pt} (h : d.Free p) : d.Free (d.old p) := by
  intro l b e
  have k := congrArg d.old e
  rw [old_foot] at k
  apply h l (!b)
  rcases p with ⟨⟨⟨i,x⟩⟩|m,j⟩
  · exact (show d.old (d.old (d.atD i (x,j))) = d.atD i (x,j) by simp).symm.trans k
  · exact k

def stub : Bool → Slot
  | false => 0
  | true => 1

def other (d : Net L X) (l : L) (b : Bool) : Dart d.Pt :=
  if h : d.thin l then (d.mid ⟨l,h⟩,stub b) else d.foot (d.rev l) b

def middle (d : Net L X) (a : d.Mid) : Slot → Dart d.Pt
  | 0 => d.foot a.val false
  | 1 => d.foot a.val true
  | 2 => (d.mid (d.mateMid a),2)

def swap (d : Net L X) (p : Dart d.Pt) : Dart d.Pt :=
  if h : ∃ z : L × Bool, p = d.foot z.1 z.2 then d.other h.choose.1 h.choose.2
  else match p with
    | (.inl _,_) => d.old p
    | (.inr m,k) => d.middle m k

theorem swap_foot (d : Net L X) (l : L) (b : Bool) : d.swap (d.foot l b) = d.other l b := by
  have h : ∃ z : L × Bool, d.foot l b = d.foot z.1 z.2 := ⟨(l,b),rfl⟩
  unfold swap
  rw [dif_pos h]
  obtain ⟨e,f⟩ := foot_inj (congrArg Prod.fst h.choose_spec)
  rw [← e,← f]

theorem swap_free {p : Dart (X i)} (u : d.Free (d.atD i p)) :
    d.swap (d.atD i p) = d.atD i ((d.part i).mate p) := by
  unfold swap
  rw [dif_neg (by rintro ⟨z,e⟩; exact u _ _ e)]
  rfl

@[simp] theorem swap_mid (m : d.Mid) (k : Slot) :
    d.swap (d.mid m,k) = d.middle m k := by
  unfold swap
  rw [dif_neg (by rintro ⟨z,e⟩; cases e)]
  rfl

@[simp] theorem swap_other (d : Net L X) (l : L) (b : Bool) :
    d.swap (d.other l b) = d.foot l b := by
  unfold other
  split
  · rw [swap_mid]
    cases b <;> rfl
  · rw [swap_foot]
    rename_i h
    simp [other,d.thin_rev,h]

theorem swap_flip (d : Net L X) : Function.Involutive d.swap := by
  rintro ⟨v,k⟩
  cases v with
  | inl v =>
    obtain ⟨i,x⟩ := v
    change d.swap (d.swap (d.atD i (x,k))) = d.atD i (x,k)
    by_cases u : d.Free (d.atD i (x,k))
    · rw [swap_free u,swap_free (show d.Free (d.atD i _) from u.opposite),flip_flip]
    unfold Free at u
    push Not at u
    obtain ⟨l,b,e⟩ := u
    rw [e,swap_foot,swap_other]
  | inr m =>
    change d.swap (d.swap (d.mid m,k)) = (d.mid m,k)
    rcases slot_cases k with rfl|rfl|rfl <;> simp [middle,swap_foot,other,m.property,stub]

def graph (d : Net L X) : Graph d.Pt := ⟨d.swap,d.swap_flip⟩

end Net
end
end SCG.Graph
