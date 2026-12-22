import SCGViaColour
import SCGTowerCompare

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
structure Plain (n : ℕ) (x : F) : Prop where
  norm : Physical x
  ceil : Ceiling (n+3) x

structure Band (n : ℕ) (i : Idx) where
  val : F
  ok : Plain n val
  low : AtMost i val

abbrev Base (n : ℕ) := Band n d1
abbrev Arg (n : ℕ) := Band n d2

structure Hue (n : ℕ) where
  val : F
  ok : Plain n val
  high : Hi ⊤ val
  ordinary : val < S

structure Zone (n : ℕ) where
  x : High
  two : x.q = 2
  lim : Ceiling (n+3) x.val

def body : F → F
  | nil => nil
  | node _ a _ => a
def tail : F → F
  | nil => nil
  | node _ _ t => t

theorem split (e : x ≠ nil) : x = node (rootIdx x) (body x) (tail x) := by
  cases x
  · contradiction
  rfl

theorem body_lt (e : x ≠ nil) : (body x).count < x.count := by
  cases x with
  | nil => contradiction
  | node => simp [body,count_node]

theorem tail_lt (e : x ≠ nil) : (tail x).count < x.count := by
  cases x with
  | nil => contradiction
  | node => simp [tail,count_node]

theorem plain_nil (n : ℕ) : Plain n nil := ⟨norm_nil,ceiling_nil⟩
theorem Plain.body (m : Plain n x) : Plain n (body x) := by
  cases x with
  | nil => exact m
  | node => exact ⟨m.norm.args,m.ceil.args⟩

theorem Plain.tail (m : Plain n x) : Plain n (tail x) := by
  cases x with
  | nil => exact m
  | node => exact ⟨m.norm.rest,m.ceil.rest⟩

theorem Plain.cut (m : Plain n x) : Plain n x.hdTop ∧ Plain n x.kids := by
  have u := m.ceil
  have v : Ceiling (n+3) (high ⊤ x ++ low ⊤ x) := by rwa [high_low]
  obtain ⟨a,b⟩ := ceiling_cat.mp v
  exact ⟨⟨m.norm.high _,a⟩,m.norm.low _,b⟩

theorem via_body (l : i ≤ rootIdx x) : Via i x (body x) := by
  cases x with
  | nil => exact .refl _ _
  | node => exact .down l

theorem via_tail (i : Idx) (x : F) : Via i x (tail x) := by
  cases x with
  | nil => exact .refl _ _
  | node => exact .next

theorem one_two : d1 ≤ d2 := WithTop.coe_le_coe.mpr (by decide)
theorem Band.level (m : d0 ≤ i) (x : Band n i) : rootIdx x.val ≤ i := by
  obtain ⟨x,h,l⟩ := x
  cases x with
  | nil => exact m
  | node => exact l.1

theorem base_level (x : Base n) : rootIdx x.val ≤ d1 := x.level (Three.min _)

theorem eq_level {x y : Base n} (e : Thin x.val ↔ Thin y.val) : rootIdx x.val = rootIdx y.val := by
  rcases Three.low_cases (base_level x) with a|a
  · exact a.trans (e.mp a).symm
  rcases Three.low_cases (base_level y) with b|b
  · exact (e.mpr b).trans b.symm
  exact a.trans b.symm

theorem level_le {x y : Base n} (e : Thin y.val → Thin x.val) : rootIdx x.val ≤ rootIdx y.val := by
  rcases Three.low_cases (base_level y) with b|b
  · exact (e b).le.trans b.ge
  exact (base_level x).trans b.ge

theorem via_base {x y : Base n}
    (v : Via (rootIdx y.val) x.val y.val) : y.val ≤ x.val := by
  generalize h : y.val = a at v ⊢
  cases a with
  | nil => exact nil_le
  | node => exact v.le x.ok.norm

def emptyHue (n : ℕ) : Hue n := ⟨nil,plain_nil _,all_nil,nil_lt_node⟩

def Zone.init (z : Zone n) : Tower.State :=
  ⟨z.x,.base (n+3),Fit.base z.two (by omega) z.lim⟩

theorem Zone.plain (z : Zone n) : Plain n z.x.val := ⟨z.x.normal,z.lim⟩

#print axioms eq_level
#print axioms Zone.init

end
end SCG.Relay
