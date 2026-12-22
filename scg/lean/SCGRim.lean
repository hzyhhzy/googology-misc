import SCGCluster
import SCGChord

namespace SCG
noncomputable section
open scoped Classical
variable {V W I J : Type} {R : V → V → Prop} {S : W → W → Prop}
  {s t u : Set V} {x y z : V}
def Meets (s t : Set W) := ∃ x ∈ s, x ∈ t

def AlternationFree (S : W → W → Prop) (core : Set W) (port : ℕ → Set W) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    ∀ U V : Set W, U ⊆ core → V ⊆ core → Joined S U → Joined S V →
      Meets U (port a) → Meets V (port b) → Meets U (port c) → Meets V (port d) → Meets U V

/-- Components outside the disk are grouped into numbered intervals.
Only the order of the intervals, and not the order of ports inside one
interval, is used. -/
structure Rim (S : W → W → Prop) (k : ℕ) where
  symm : ∀ x y, S x y → S y x
  core : Set W
  group : W → ℕ
  high : ℕ
  port : ℕ → Set W
  bound : ∀ a w, w ∈ port a → a ≤ high
  capacity : ∀ a, ∃ s : Finset W, s.card ≤ k ∧ ∀ x ∈ port a, x ∈ s
  same : ∀ x y, x ∉ core → y ∉ core → S x y → group x = group y
  reach : ∀ x y, x ∈ core → y ∉ core → S x y → x ∈ port (group y)
  disk : AlternationFree S core port

namespace Rim
variable {k : ℕ} {m : Minor R S} {D : Rim S k}

structure Spans (D : Rim S k) (m : Minor R S) : Prop where
  inner : ∀ i, Meets (m.part i) D.core
  outer : ∀ i, Meets (m.part i) D.coreᶜ

def cell (D : Rim S k) (m : Minor R S) (i : V) (x : W) :=
  cluster S (m.part i ∩ D.core) x

def pick (D : Rim S k) (s : Set W) :=
  if h : ∃ a, Meets s (D.port a) then h.choose else 0

def land (D : Rim S k) (m : Minor R S) (i : V) (x : W) :=
  if x ∈ D.core then D.pick (D.cell m i x) else D.group x

variable {i j : V} {a b c d : ℕ} {u v : W}

theorem outer_land (m : Minor R S) (i : V) (hu : u ∉ D.core) : D.land m i u = D.group u :=
  if_neg hu

theorem in_cell (l : u ∈ D.cell m i v) : u ∈ m.part i ∩ D.core :=
  cluster_sub _ _ _ l

theorem same_land (h : v ∈ D.cell m i u) : D.land m i v = D.land m i u := by
  have z : u ∈ D.core := by
    obtain ⟨t,c,_,m,_⟩ := h
    exact (c m).2
  have e : D.cell m i v = D.cell m i u := cluster_same h
  simp [land,z,(in_cell h).2,e]

variable (h : D.Spans m)

theorem Spans.cell_port (h : D.Spans m) (p : u ∈ m.part i) (q : u ∈ D.core) :
    Meets (D.cell m i u) (D.port (D.land m i u)) := by
  obtain ⟨x,l,r⟩ := h.outer i
  obtain ⟨v,j,w,_,t,z⟩ := (m.connected i).exit D.symm (show u ∈ m.part i ∩ D.core from ⟨p,q⟩) l r
  have ex : ∃ a, Meets (D.cell m i u) (D.port a) :=
    ⟨_,v,j,D.reach v w (in_cell j).2 t z⟩
  rw [land,if_pos q,pick,dif_pos ex]
  exact ex.choose_spec

theorem Spans.carries (h : D.Spans m) (p : u ∈ m.part i) :
    Meets (m.part i) (D.port (D.land m i u)) := by
  by_cases q : u ∈ D.core
  · obtain ⟨v,hv,w⟩ := h.cell_port p q
    exact ⟨v,(in_cell hv).1,w⟩
  obtain ⟨x,l,r⟩ := h.inner i
  obtain ⟨v,j,w,_,t,z⟩ := (m.connected i).exit D.symm
    (show u ∈ m.part i ∩ D.coreᶜ from ⟨p,q⟩) l (not_not.mpr r)
  have cell := joined_cluster (R := S) (show u ∈ m.part i ∩ D.coreᶜ from ⟨p,q⟩)
  have fact {v} (t : v ∈ cluster S (m.part i ∩ D.coreᶜ) u) : v ∉ D.core := (cluster_sub _ _ _ t).2
  have eq := cell.go (fun y => D.group y = D.group u)
    (fun a pa b pb e g => (D.same a b (fact pa) (fact pb) e).symm.trans g)
    u (cluster_self ⟨p,q⟩) rfl v j
  have inw : w ∈ D.core := not_not.mp t
  have hh := D.reach _ _ inw (fact j) (D.symm _ _ z)
  rw [outer_land _ _ q,← eq]
  exact ⟨w,by assumption,hh⟩

/-- A chord has a connected witness in the disk, using cells allocated
to its two endpoints only. -/
def Chord (D : Rim S k) (m : Minor R S) (a b : ℕ) :=
  ∃ U, U ⊆ D.core ∧ Joined S U ∧ Meets U (D.port a) ∧ Meets U (D.port b) ∧
    ∀ u ∈ U, ∃ i, u ∈ m.part i ∧ (D.land m i u = a ∨ D.land m i u = b)

theorem Chord.rev (t : D.Chord m a b) : D.Chord m b a := by
  obtain ⟨U,l,j,x,y,g⟩ := t
  exact ⟨U,l,j,y,x,fun u h => (g u h).imp fun _ e => ⟨e.1,e.2.symm⟩⟩

theorem chords (D : Rim S k) (m : Minor R S) : Chords (D.Chord m) := by
  refine ⟨Chord.rev,?_⟩
  rintro a b c d p q r ⟨U,h,i,x,y,f⟩ ⟨V,l,j,w,z,g⟩
  obtain ⟨u,m1,m2⟩ := D.disk _ _ _ _ p q r U V h l i j x w y z
  obtain ⟨s,hs,e⟩ := f _ m1
  obtain ⟨t,ht,n⟩ := g _ m2
  obtain rfl := m.apart hs ht
  omega

#print axioms Spans.carries
#print axioms chords
end Rim

end
end SCG
