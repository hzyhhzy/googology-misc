import HardyGM.DirectStart
import HardyGuard
import HardySchedule

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Graph
namespace Start

open Relay
variable {n : ℕ}

def unused : Tag := (7,false,true)

theorem not_used (e : Expr n) : e.colour ≠ some unused := by
  cases e <;> simp [Expr.colour,Expr.kind,baseTag,Relay.tag,unused]

def marker (n : ℕ) := (palette n).control unused

theorem marker_full (n : ℕ) : (marker n).Full := (palette n).kit.full _
theorem marker_cyclic (n : ℕ) : (marker n).Cyclic := (palette n).kit.cyclic _
theorem marker_separate (n : ℕ) (e : Expr n) : ¬ (marker n).Top ((kit n).part e) := by
  intro h
  have eq := (distinct n).colour (x := .inl unused) (y := e.kind) h
  exact not_used e eq.symm

theorem marker_pattern {V : Type} [Fintype V] {G : Graph V} {t : Pattern (Expr n)}
    (b : Pattern.Built (kit n) t G) : ¬ (marker n).Top G := by
  rintro ⟨f,⟨q⟩⟩
  obtain ⟨i,m⟩ := b.chart.locate q (marker_cyclic n)
  exact marker_separate n (t.label i) ⟨_,⟨(b.chart.part i).project q (marker_full n) m⟩⟩

theorem marker_net {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
    [Fintype I] [Fintype L] (d : Net L X) (h : ∀ i, ¬ (marker n).Top (d.part i)) :
    ¬ (marker n).Top d.graph := by
  rintro ⟨f,⟨q⟩⟩
  have reg := marker_full n
  have b := Net.single_part q ((marker_cyclic n).linked reg) reg ((palette n).top unused)
  exact h _ ⟨_,⟨b.model q reg⟩⟩


theorem of_code {V W : Type} {G : Graph V} [Fintype W] (H : Graph W)
    (a : G.Top (code H).2) : G.Top H := a.trans (rename_top _ _)

theorem different (n : ℕ) : ¬ (marker n).Top (guard n).2 := by
  intro h
  have q : (marker n).Top (watch n) := of_code (watch n) h
  have eq : unused = spare := (palette n).reflects q
  exact (by decide : unused ≠ spare) eq

theorem separate (B : Builder n) (x : Slice n) : ¬ (marker n).Top (B.encode x).2 := by
  intro h
  let _ := B.finite
  exact marker_net (B.engine (unpack x)) (fun i => marker_pattern (B.built i.1))
    (of_code (B.engine (unpack x)).graph h)

theorem simple_drum {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : 3 ≤ k) :
    (Drum.graph σ).Simple := by
  have p (x : Fin k) : Drum.next x ≠ Drum.prev x := by
    simp only [Fin.ext_iff,Drum.next,Drum.prev,ne_eq]
    split_ifs <;> omega
  refine ⟨fun p _ => Drum.full σ (by omega) p,?_⟩
  rintro ⟨x,u⟩ i j _ _ h
  rcases slot_cases i with rfl|rfl|rfl <;> rcases slot_cases j with rfl|rfl|rfl <;>
    simp [p x,Ne.symm (p x)] at h ⊢

theorem marker_simple (n : ℕ) : (marker n).Simple :=
  simple_drum _ (by have := (palette n).big; omega)

variable {V W : Type} {G : Graph V} {H : Graph W} {a b c : ℕ}

theorem strip_pad (e : G.Full) (h : G.Top (Hardy.padded H a b)) : G.Top H := by
  obtain ⟨g,⟨u⟩⟩ := h
  choose f hf using fun v => hub_only (u.cubic _ (e.cubic v))
  have j : g = Hardy.inc a b ∘ (hub ∘ f) := funext hf
  rw [j] at u
  exact ⟨f,⟨(Hardy.pull u).compress⟩⟩

theorem strip_tag (e : G.Full) {x : Code}
    (h : G.Top (Hardy.tag x a b).val.2) : G.Top x.2 :=
  strip_pad (a := a) (b := b) e (h.trans (rename_top _ _))

theorem strip_pack (e : G.Full) {x : Code}
    (h : G.Top (pack x c a b).val.2) : G.Top x.2 :=
  strip_tag (a := 0) (b := c) e (strip_tag (x := token x c) (a := a) (b := b) e h)

#print axioms separate
#print axioms marker_simple
#print axioms strip_pack

end Start
end
end SCG.Hardy
