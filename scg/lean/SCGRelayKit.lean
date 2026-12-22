import SCGZoneKit
import SCGCombined
import SCGCompactLoom

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
open Graph.Cylinder
def startBudget (n : ℕ) := (Tower.Tier.base (n+3)).size Zone.pad

def palette (n : ℕ) : Drum.Palette Tag where
  size := Fintype.card Tag
  idx := Fintype.equivFin Tag
  inj := (Fintype.equivFin Tag).injective
  ports := 3
  M := Loom.compact (startBudget n)+1
  rows := by unfold Loom.compact; omega

theorem table_size (n : ℕ) : (palette n).size = 32 := by
  change Fintype.card Tag = _
  simp [Tag]

theorem room (s : ℕ) : Loom.threshold s + 65 ≤ Scale.size s := by
  have m : 6 ≤ Scale.m s := by unfold Scale.m; omega
  have g : 6*6 ≤ Scale.grid s := Nat.mul_le_mul m m
  have d := Scale.stride_large s
  have b := Scale.half s
  unfold Scale.size
  unfold Loom.threshold Scale.cap
  unfold Scale.defects Scale.cap Scale.extra at d
  omega

theorem size_control (n : ℕ) (a : Tag) : Fintype.card ((palette n).Space a) <
    Fintype.card (Site (Scale.size (startBudget n))) := by
  have e : Fintype.card ((palette n).Space a) = (palette n).n * 2 := by
    simp [Drum.Palette.Space,Drum.Pt]
  have l : (palette n).M + 2 * (palette n).size ≤ Scale.size (startBudget n) := by
    rw [table_size]
    exact (Nat.add_le_add_right (Loom.compact_le _) 65).trans (room _)
  have h := (Nat.le_add_right _ (2*(palette n).size)).trans l
  have lt := Nat.mul_le_mul l h
  have v := room (startBudget n)
  have g := Nat.le_mul_of_pos_right (Scale.size (startBudget n))
    (show 0 < Scale.size (startBudget n) by omega)
  rw [e,Stamp.base_card,Drum.Palette.n,show (palette n).ports = 3 from rfl]
  omega

theorem zones (z : Zone n) : z.D.Cover (startBudget n) :=
  Tower.cover (q := n+3) rfl z.two Zone.pad

theorem distinct (n : ℕ) : Combined.Distinct (palette n) (Zone.kit n) := by
  constructor
  · intro a z
    exact (zones z).exclude_compact (Tower.trim _ _) (palette n) a (Nat.lt_succ_self _)
  intro z a h
  obtain ⟨f,⟨r⟩⟩ := h
  have t := z.D.board.fabric.old_inj (Tower.root z.init)
  exact (size_control n a).not_ge (Fintype.card_le_of_injective _ (r.inj.comp t))

abbrev points (n : ℕ) (a : Expr n) := Combined.Space (palette n) (Zone.kit n) a.kind
abbrev kit (n : ℕ) : Kit (points n) := (Combined.kit (palette n) (Zone.kit n)).relabel Expr.kind
def marked (a : Expr n) := Combined.control a.kind
def mark (n : ℕ) : Pattern.Marked (kit n) marked :=
  (Combined.marked (palette n) (Zone.kit n)).relabel Expr.kind

variable {v w : Expr n}
theorem same (l : ((kit n).part v).Top ((kit n).part w)) : v.colour = w.colour :=
  (distinct n).colour (x := v.kind) (y := w.kind) l

theorem safe (v : Expr n) (g : marked v) : Scheme.Safe (kit n) v :=
  fun w f l => (distinct n).safe (x := v.kind) g w.kind f l

theorem pins (m : marked v) {g : points n v → points n w}
    (r : Routing ((kit n).part v) ((kit n).part w) g)
    (u : (kit n).openAt v k) (j : (kit n).openAt w p)
    (e : g ((kit n).pin v k) = (kit n).pin w p) : p = k :=
  (distinct n).pins (x := v.kind) (y := w.kind) m r u j e

theorem ctrl (m : marked v) (u : k < 3) : (kit n).openAt v k := by
  change (Combined.kit (palette n) (Zone.kit n)).openAt v.kind k
  change Combined.control v.kind at m
  generalize h : v.kind = y at m ⊢
  cases y with
  | inl => exact u
  | inr => exact (show False from m).elim

#print axioms distinct
#print axioms pins
#print axioms mark

end
end SCG.Relay
