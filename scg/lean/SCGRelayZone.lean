import SCGRelaySplit

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
namespace Zone
variable {z : Zone n} {d : Tower.State} {r : Fin 4} {h : Tier}

abbrev Point (z : Zone n) := Tower.Pos z.init

theorem visible (s : z.Point) : Seen d2 z.x.val s.1.x.val :=
  (Tower.whole s (q := n+3) rfl z.two).2

theorem frame (s : z.Point) : Plain n s.1.x.val :=
  ⟨s.1.x.normal,(visible s).ceiling z.lim⟩

theorem last {d' : Tower.State} (e : Tower.Step d r d' k) (u : h.Prefix d'.tier) :
    h.Prefix d.tier ∨ h.colour = d.x.colour := by
  cases e with
  | enter l =>
    rcases u.last with rfl|g
    · exact Or.inr rfl
    exact Or.inl g
  | turn => exact Or.inl (u.trans (Tier.cut_prefix ..))

theorem source (s : z.Point) (e : h.Prefix s.1.tier) (m : h.special = false) :
    ∃ t : z.Point, h.colour = t.1.x.colour := by
  obtain ⟨c,p⟩ := s
  induction p with
  | root =>
    change h.Prefix (.base (n+3)) at e
    cases e
    cases m
  | @step d p a ih =>
    rcases last a.step e with g|v
    · exact ih g
    exact ⟨⟨d,p⟩,v⟩

structure Sub (z : Zone n) (x : F) : Prop where
  ok : Plain n x
  less : x.count < z.x.val.count
  via : ∀ i, i ≤ d2 → Via i z.x.val x

theorem header (s : z.Point) : z.Sub s.1.x.colour := by
  have g := visible s
  have u : Plain n s.1.x.arg := (frame s).body
  refine ⟨u.cut.1,?_,?_⟩
  · exact ((head_count _).trans_lt (show s.1.x.arg.count < s.1.x.val.count by
      rw [High.val,count_node]; omega)).trans_le g.count_le
  intro i m
  exact (g.mono m).via.trans ((Via.down
    (m.trans (WithTop.coe_le_coe.mpr s.1.x.high))).trans (Via.high _ _ _))

theorem ceilingBlock (s : z.Point) (m : s.1.tier.special = false) :
    z.Sub s.1.tier.colour := by
  obtain ⟨t,e⟩ := source s (Tier.Prefix.refl _) m
  rw [e]
  exact header t

theorem upperHigh (s : z.Point) (m : s.1.tier.special = false) :
    Hi ⊤ s.1.tier.colour := by
  obtain ⟨t,e⟩ := source s (Tier.Prefix.refl _) m
  rw [e]
  exact hi_high ..

theorem fork (s : z.Point) (b : Bool) : z.Sub (s.1.x.arm b) := by
  have g := visible s
  refine ⟨?_,(s.1.x.below b).trans_le g.count_le,?_⟩
  · have f := frame s
    cases b
    · exact f.body.cut.2
    exact f.tail
  intro i m
  apply (g.mono m).via.trans
  intro j a t w
  exact ⟨_,le_rfl,s.1.x.arm_seen b (m.trans (WithTop.coe_le_coe.mpr s.1.x.high)) w⟩

theorem small (s : z.Point) (b : Bool) (m : ¬∃ v : High, s.1.x.arm b = v.val) :
    AtMost d1 (s.1.x.arm b) := by
  have u := s.1.x.upper b
  have g := s.1.x.physical b
  generalize e : s.1.x.arm b = x at m u g ⊢
  cases x with
  | nil => exact all_nil
  | node i a t =>
    cases i using WithTop.recTopCoe with
    | top => exact ((WithTop.coe_lt_top _).not_ge u.1).elim
    | coe p =>
      by_cases h : 2 ≤ p
      · exact (m ⟨⟨p,a,t,h,g⟩,rfl⟩).elim
      exact g.atMost.mono (WithTop.coe_le_coe.mpr (by omega))

def upper (s : z.Point) (m : s.1.tier.special = false) : Hue n :=
  ⟨_,(ceilingBlock s m).ok,upperHigh s m,s.1.ok.valid.ordinary m⟩

def actual (s : z.Point) (m : ¬s.1.sat) : Hue n :=
  ⟨_,(header s).ok,hi_high ..,(s.1.ok.head.1.lt_of_ne m).trans_le s.1.ok.valid.cap⟩

def low (s : z.Point) (b : Bool) (m : AtMost d1 (s.1.x.arm b)) : Base n :=
  ⟨_,(fork s b).ok,m⟩

#print axioms header
#print axioms ceilingBlock
#print axioms small
end Zone

end
end SCG.Relay
