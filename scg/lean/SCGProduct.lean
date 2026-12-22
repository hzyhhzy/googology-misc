import SCGCover

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

structure Stage (A : Type) where
  prev : List A
  cap : O

def Gauge.stage (g : Gauge D R γ) (s : P.Pt) (l : List A) : Stage A :=
  ⟨l,g.val s l⟩

structure Gauge.Allows (g : Gauge D R γ) (s : P.Pt) (p : Stage A) : Prop where
  live : Live D R s p.prev
  le : g.val s p.prev ≤ p.cap
  lt : p.cap < κo (j+1)
  name : Hull γ (P.names s) p.cap

namespace Gauge

theorem allows (g : Gauge D R γ) (h : Live D R s l) : g.Allows s (g.stage s l) :=
  ⟨h,le_rfl,g.bound h,g.ctrl h⟩

variable {g : Gauge D R γ} {p : Stage A}

theorem Allows.grow (u : g.Allows s p) (e : P.ext s s') : g.Allows s' p :=
  ⟨u.live.grow e,(g.mono e u.live).trans u.le,u.lt,u.name.mono le_rfl (P.grow e)⟩

theorem Allows.step (u : g.Allows s p) (e : D.on s x) (f : Fresh R p.prev x) :
    ∃ q, g.Allows s q ∧ q.cap < p.cap ∧ q.prev = x::p.prev :=
  ⟨_,g.allows (u.live.cons e f),(g.step (u.live.cons e f)).trans_le u.le,rfl⟩

end Gauge

def Family.pair (D : Family P A) (E : Family P B) : Family P (A × B) :=
  ⟨fun s x => D.on s x.1 ∧ E.on s x.2,fun e h => ⟨D.grow e h.1,E.grow e h.2⟩⟩

def both (R : A → A → Prop) (S : B → B → Prop) (x y : A × B) := R x.1 y.1 ∧ S x.2 y.2

def tupleKey (j : ℕ) (a b : O) := ψ (j+1) a + b

theorem tuple_lt (ha : a < κo (j+1)) (hb : b < κo (j+1)) (e : t < a) :
    tupleKey j t b < tupleKey j a u :=
  (psi_principal _ _ (psi_strict (C.base (e.trans ha)) e)
    (hb.trans_le (le_psi _ _))).trans_le le_self_add

theorem tuple_small (hb : b < κo (j+1)) : tupleKey j a b < κo (j+2) :=
  Ω_principal _ (ψ_small _ _) (hb.trans (level_lt (Nat.lt_succ_self _)))

theorem tuple_ctrl (l : Λ ≤ γ) (a' : Hull γ (P.names s) a) (b' : Hull γ (P.names s) b)
    (h : a < κo (j+1)) : Hull γ (P.names s) (tupleKey j a b) :=
  (a'.psi (h.le.trans ((below_limit _).le.trans l)) (.base h)).add b'

def rectangles (g : Gauge D R γ) (f : Gauge E S γ) (l : Λ ≤ γ) :
    Cover (D.pair E) (both R S) γ where
  Item := Stage A × Stage B
  valid s i := g.Allows s i.1 ∧ f.Allows s i.2
  accepts i x := Fresh R i.1.prev x.1 ∧ Fresh S i.2.prev x.2
  key i := tupleKey j i.1.cap i.2.cap
  bound h := tuple_small h.2.lt
  ctrl h := tuple_ctrl l h.1.name h.2.name h.1.lt
  grow e h := ⟨h.1.grow e,h.2.grow e⟩
  split := by
    rintro s ⟨p,q⟩ x ⟨hp,hq⟩ ⟨d,e⟩ ⟨a,b⟩
    obtain ⟨u,hu,lu,ru⟩ := hp.step d a
    obtain ⟨v,hv,lv,rv⟩ := hq.step e b
    refine ⟨[(u,q),(p,v)],?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨⟨hu,hq⟩,tuple_lt hp.lt hq.lt lu⟩
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨⟨hp,hv⟩,add_lt_add_right lv _⟩
    rintro t _ y _ ⟨i,z⟩ h
    by_cases o : R x.1 y.1
    · exact ⟨(p,v),by simp,i,by change Fresh S v.prev y.2; rw [rv]; exact z.cons (fun r => h ⟨o,r⟩)⟩
    exact ⟨(u,q),by simp,by change Fresh R u.prev y.1; rw [ru]; exact i.cons o,z⟩

theorem Fixed.product (a : Fixed D R) (b : Fixed E S) : Fixed (D.pair E) (both R S) := by
  obtain ⟨n,⟨g⟩,⟨f⟩⟩ := a.pair b
  apply (rectangles g f (budget_large _)).fixed
  intro s
  refine ⟨[(g.stage s [],f.stage s [])],?_,?_⟩
  · intro p m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨g.allows (Live.nil _),f.allows (Live.nil _)⟩
  intro s' e x h
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change Fresh R [] x.1 ∧ Fresh S [] x.2
  simp [Fresh]

#print axioms Fixed.product

end
end SCG.Upper
