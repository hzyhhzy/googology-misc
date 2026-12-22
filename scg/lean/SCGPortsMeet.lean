import SCGPorts

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W}
  {s : Set V} {x y z : V} {n m : ℕ} {p q r : Dart V}
variable {c : Minor G.Adj H.Adj} {a b e : Dart W}

namespace Ports
variable {t : Ports c}

namespace Forward

theorem src (h : t.Forward a p) : a.1 ∈ c.part p.1 := h.2.stay

theorem meet (h : t.Forward a p) (k : t.Forward b q) (e : a.1 = b.1)
    (d : a.1 ≠ t.base p.1) : p = q := by
  have s := c.apart h.src (e.symm ▸ k.src : a.1 ∈ c.part q.1)
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := q
  obtain rfl : x = y := s
  exact Prod.ext rfl ((t.fork x).meet (i := i) (j := j) h.2 k.2 e d)

theorem go (h : t.Forward a p) (d : a ≠ t.out p) :
    ∃ b, t.Forward b p ∧ (H.mate a).1 = b.1 := by
  obtain ⟨b,g,e⟩ := (h.2.next d).1
  exact ⟨b,⟨h.1,g⟩,e⟩

theorem back (h : t.Forward a p) (d : a.1 ≠ t.base p.1) :
    ∃ b, t.Forward b p ∧ (H.mate b).1 = a.1 := by
  obtain ⟨b,g,e⟩ := h.2.prev d
  exact ⟨b,⟨h.1,g⟩,e⟩

theorem stays (h : t.Forward a p) :
    (H.mate a).1 ∈ c.part p.1 ↔ a ≠ t.out p := by
  constructor
  · rintro r rfl
    exact t.outside h.1 r
  intro d
  obtain ⟨b,g,e⟩ := h.go d
  exact e.symm ▸ g.src

theorem away (h : t.Forward a p) (d : a ≠ t.out p) : (H.mate a).1 ≠ t.base p.1 := by
  intro e
  have k : H.lengthIn (c.part p.1) (t.base p.1) (H.mate a).1 =
      H.lengthIn (c.part p.1) (t.base p.1) a.1 + 1 := (h.2.next d).2
  rw [e,at_self (t.atBase _)] at k
  omega

theorem unique (h : t.Forward a p) (k : t.Forward a q) : p = q := by
  have v := c.apart h.src k.src
  have eq := h.stays.symm.trans ((show _ ↔ (H.mate a).1 ∈ c.part q.1 by rw [v]).trans k.stays)
  by_cases d : a = t.out p
  · exact t.port_inj h.1 k.1 (d.symm.trans (by_contra fun n => eq.mpr n d))
  obtain ⟨b,hb,e⟩ := h.go d
  obtain ⟨e',he,l⟩ := k.go (eq.mp d)
  exact hb.meet he (e.symm.trans l) (e ▸ h.away d)

theorem no_back (h : t.Forward a p) (k : t.Forward (H.mate a) q) (d : H.mate a ≠ t.out q) :
    False := by
  have u := k.stays.mpr d
  rw [flip_flip] at u
  have r := c.apart h.src u
  have g := (k.2.next d).2
  have f := (h.2.next (h.stays.mp (r.symm ▸ k.src))).2
  rw [flip_flip] at g
  rw [r] at f
  omega

end Forward

def Reverse (t : Ports c) (a : Dart W) (p : Dart V) : Prop :=
  t.Forward (H.mate a) (G.mate p) ∧ H.mate a ≠ t.out (G.mate p)

def Runs (t : Ports c) (a : Dart W) (p : Dart V) := t.Forward a p ∨ t.Reverse a p

theorem Reverse.src (h : t.Reverse a p) : a.1 ∈ c.part (G.mate p).1 := by
  simpa only [flip_flip] using h.1.stays.mpr h.2

theorem Reverse.away (h : t.Reverse a p) : a.1 ≠ t.base (G.mate p).1 := by
  simpa only [flip_flip] using h.1.away h.2

end Ports

end
end SCG.Graph
