import SCGGroup

namespace SCG.Incidence
noncomputable section
open scoped Classical
variable {X Y Z E F H I J : Type}
  {A : Incidence X E} {B : Incidence Y F} {C : Incidence Z H}
  {f : X → Y} {g : Y → Z} {i : I} {j : J}
  {x : X} {y : Y} {p p' : E} {q q' : F}

namespace Model
variable {L : Incidence I E} {e : Group B J} {φ : I → J}
  {r : Model L e.core φ}

def Visit (r : Model L e.core φ) (j : J) (p : E) :=
  j ∈ L.free e.core φ ∧
    ∃ a ∈ r.net p, ∃ b ∈ r.net p, e.core.pin j a ∧ e.core.pin j b ∧ a ≠ b

def fill (r : Model L e.core φ) (p : E) :=
  {q | q ∈ r.net p ∨ ∃ j, r.Visit j p ∧ q ∈ (e.cell j).wire ∧ q ∉ e.outer}

theorem Visit.apart (n : e.Narrow) (h : r.Visit j p) (k : r.Visit j p') : p = p' := by
  obtain ⟨_,a,ha,b,hb,ai,bi,ab⟩ := h
  obtain ⟨_,c,hc,d,hd,ci,di,cd⟩ := k
  rcases n _ _ _ _ _ ai bi ci di ab cd with h|h|h|h
  · exact r.apart (h ▸ ha : c ∈ _) hc
  · exact r.apart (h ▸ ha : d ∈ _) hd
  · exact r.apart (h ▸ hb : c ∈ _) hc
  exact r.apart (h ▸ hb : d ∈ _) hd

theorem filled (h : q ∈ r.fill p) (k : q ∈ e.outer) : q ∈ r.net p := by
  rcases h with h|⟨_,_,_,v⟩
  · exact h
  exact (v k).elim

theorem fill_apart (n : e.Narrow) (h : q ∈ r.fill p) (k : q ∈ r.fill p') : p = p' := by
  by_cases o : q ∈ e.outer
  · exact r.apart (filled h o) (filled k o)
  have no : ∀ {p}, q ∈ r.net p → False := fun v => o (r.lives v).2
  obtain ⟨i,u,a,_⟩ := (show _ ∨ _ from h).resolve_left no
  obtain ⟨j,v,b,_⟩ := (show _ ∨ _ from k).resolve_left no
  obtain rfl : i = j := by_contra fun ne => o (Group.overlap a b ne)
  exact u.apart n v

theorem fill_lives (h : q ∈ r.fill p) : p ∈ L.wire ∧ q ∈ B.wire := by
  rcases h with h|⟨_,⟨_,_,a,_⟩,m,_⟩
  · exact ⟨(r.lives h).1,e.inside (r.lives h).2⟩
  exact ⟨(r.lives a).1,Group.orig m⟩

def unused (e : Group B J) (L : Incidence I E) (φ : I → J) :=
  {y | y ∈ B.node ∧ e.site y ∈ L.free e.core φ}

theorem Visit.pass (h : r.Visit j p) (m : e.Pass) :
    Joined (B.through (unused e L φ)) (e.openCell j (r.net p)) := by
  obtain ⟨u,a,b,_,_,c,_⟩ := h
  apply (m j _ ⟨a,b,c⟩).mono
  rintro q _ q' _ ⟨y,⟨v,rfl⟩,z,w⟩
  exact Or.inr ⟨y,⟨v,u⟩,z,w⟩

theorem Visit.sub (h : r.Visit j p) : e.openCell j (r.net p) ⊆ r.fill p := by
  rintro q ⟨d,u|u⟩
  · exact Or.inl u
  exact Or.inr ⟨_,h,d,u⟩

end Model

end
end SCG.Incidence
