import HardyRoute
import HardyNormal

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F Upper
open Buchholz (O val val_E)
variable {f P : ℕ → ℕ} {b n p h : ℕ} {α : O} {l : List O}

def March (f : ℕ → ℕ) : ℕ → O → List O → Prop
  | _,_,[] => True
  | b,a,y::l => y < a ∧ Named (f b) y ∧ ∃ c ≤ f b, March f c y l

def markup (f : ℕ → ℕ) (b : ℕ) := f b + quota (f b+3)

theorem Tame.markup (u : Tame f) : Tame (SCG.Hardy.markup f) :=
  u.add (quota_elem.tame.comp (u.add (Tame.const 3)))

theorem March.read (x : Terms) (r : March f b (val x.val) l) :
    ∃ t, Route (markup f) b (encode x.val) t ∧ t.length = l.length := by
  induction l generalizing x b with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons β l ih =>
    obtain ⟨v,q,c,u,w⟩ := r
    have a := (Buchholz.val_strict x.property.1 ot_E x.property.2).trans_eq val_E
    obtain ⟨y,rfl,s,m⟩ := q.term (v.trans a)
    have e := (Buchholz.val_lt_iff y.property.1 x.property.1).mp v
    have g := encode_lt y.property.1 y.property.2 x.property.1 x.property.2 e
    have z := encode_quota (segment_shelf y.property.1 y.property.2).1
      (m.mono (Nat.le_add_right (f b) 3)) (by omega) (by omega)
    obtain ⟨t,i,j⟩ := ih y w
    exact ⟨writeSegment y :: t,⟨g,z.trans (Nat.le_add_left ..),c,
      u.trans (Nat.le_add_right ..),i⟩,by rw [List.length_cons,j];rfl⟩

theorem March.enter (r : March f n (cutoff p) l) :
    ∃ t, Route (markup f) n (first (p+8)) t ∧ t.length = l.length := by
  obtain ⟨x,q,_,v⟩ := (Named.target p).term (cutoff_lt p)
  change val x.val = cutoff p at q
  rw [← q] at r
  have s := segment_shelf x.property.1 x.property.2
  have e := before_first (encode_rooted x.property.1 x.property.2) (v.written (by omega) s.1)
  obtain ⟨t,w,z⟩ := r.read x
  exact ⟨t,w.raise e.le,z⟩

theorem Descent.march (r : Descent h (tower h n) α l) : March (tower h) n α l := by
  induction l generalizing n α with
  | nil => trivial
  | cons b l ih => exact ⟨r.1,r.2.1,_,le_rfl,ih r.2.2⟩

def Flexible (P : ℕ → ℕ) :=
  ∃ f, Tame f ∧ ∀ n t, Multi (n+1) t → ∃ l, March f n (cutoff (P n)) l ∧ t.length ≤ l.length

def FlexPoly := ∃ P, Poly P ∧ Flexible P

theorem Flexible.upper (h : Flexible P) : ∃ k, ∀ n t, Multi (n+1) t →
    n+t.length ≤ hardy (routeInput (P n+8) k n) := by
  obtain ⟨f,z,a⟩ := h
  obtain ⟨k,u⟩ := z.markup
  refine ⟨k,fun n t d => ?_⟩
  obtain ⟨l,v,w⟩ := a n t d
  obtain ⟨y,o,j⟩ := v.enter
  exact (Nat.add_le_add_left (w.trans_eq j.symm) n).trans (route_hardy u o)

theorem flex_iff : FlexPoly ↔ BoundedPoly := by
  constructor
  · rintro ⟨p,h,z⟩
    obtain ⟨k,u⟩ := z.upper
    exact ⟨_,route_poly k (h.add (Poly.const 8)),fun n t d =>
      (Nat.le_add_left ..).trans (u n t d)⟩
  intro v
  obtain ⟨p,h,k,u⟩ := standard_iff.mp (local_iff.mpr v)
  refine ⟨p,h,_,Tame.scale k,fun n t d => ?_⟩
  obtain ⟨l,w,z⟩ := u n t d
  exact ⟨l,w.march,z⟩

theorem growth_flex_iff [IsWellFounded _ (Next subcubic)] : PolyEq scg hardy ↔ FlexPoly :=
  (growth_iff.trans local_iff).trans flex_iff.symm

#print axioms Flexible.upper
#print axioms growth_flex_iff

end
end SCG.Hardy
