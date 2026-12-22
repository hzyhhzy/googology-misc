import HardySplitClock
import SCGLargeCore

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}

open Graph Upper.CutNode
namespace SocketCode
variable {p n r : ℕ} {x y : CutNode p}


abbrev Tables (n : ℕ) := Socket (Fin n) → Socket (Fin n) → Prop
abbrev Rows (n : ℕ) := Tables n × Fin 4 × (Fin n → Fin 4)
abbrev Domain (n : ℕ) := Σ k : Fin (n+1), Rows k.val

abbrev Map (x : CutNode p) (n : ℕ) :=
  x.host.graph.RegionMap x.side (Fin n)

def Discrete (x : CutNode p) (d : Map x n) : Prop :=
  d.top = x.trace.num ∧ ∀ i, (zoneOf x.side d.tag i).Subsingleton

theorem atoms (x : CutNode p) : ∃ d : Map x x.size, Discrete x d := by
  let e : x.side ≃ Fin x.size := (Fintype.equivFin _).trans (finCongr (mass.subtype _))
  obtain ⟨y,hy⟩ := x.ok.joined.some
  let tag := fun a => if h : a ∈ x.side then e ⟨a,h⟩ else e ⟨y,hy⟩
  have one : ∀ i, zoneOf x.side tag i = {(e.symm i).val} := by
    intro i
    ext z
    constructor
    · rintro ⟨hz,ht⟩
      change tag z = i at ht
      have t : e ⟨z,hz⟩ = i := by simpa only [tag,dif_pos hz] using ht
      exact congrArg Subtype.val (e.injective (t.trans (e.apply_symm_apply i).symm))
    · intro h
      have e' : z = (e.symm i).val := h
      subst z
      exact ⟨(e.symm i).property,(dif_pos (e.symm i).property).trans (e.apply_symm_apply i)⟩
  have h : ∀ i, x.host.graph.Shore (zoneOf x.side tag i) := by
    intro i
    rw [one i]
    obtain ⟨z,hz⟩ := x.ok.out
    exact shore_one _ ⟨z,fun h => hz ((show z = (e.symm i).val from h).symm ▸ (e.symm i).property)⟩
  refine ⟨⟨tag,x.trace.num,fun i => numbered _ _,x.ok.small,
    fun i => (h i).small,fun i => (h i).joined⟩,rfl,?_⟩
  intro i
  change (zoneOf x.side tag i).Subsingleton
  rw [one i]
  exact Set.subsingleton_singleton

def marks (d : Map x n) : Rows n :=
  ⟨d.table,⟨x.width,Nat.lt_succ_of_le x.ok.small⟩,fun i =>
    ⟨_,Nat.lt_succ_of_le (d.small i)⟩⟩

theorem decode {d : Map x n} {u : Map y n} (h : Discrete x d)
    (k : Discrete y u) (e : marks d = marks u) : x.rel y := by
  have a := Prod.mk.inj e
  have b := Prod.mk.inj a.2
  have ok : ∀ i, (d.leg i).Fits (u.leg i) := fun i =>
    Number.leaf _ _ x.host.simple (h.2 i) (k.2 i) (u.joined i).some
      (congrArg Fin.val (congrFun b.2 i))
  obtain ⟨f,m,l⟩ := RegionMap.transfer a.1 ok
  rw [h.1,k.1] at l
  exact ⟨congrArg Fin.val b.1,f,m,l⟩

def Code (x : CutNode p) (q : Domain n) :=
  ∃ d : Map x q.1.val, Discrete x d ∧ marks d = q.2

theorem encode (x : CutNode p) (h : x.size ≤ n) : ∃ q : Domain n, Code x q := by
  obtain ⟨d,h'⟩ := atoms x
  exact ⟨⟨⟨x.size,Nat.lt_succ_of_le h⟩,marks d⟩,d,h',rfl⟩

def key (x : CutNode p) (h : x.size ≤ n) := (encode x h).choose

theorem key_rel (x y : CutNode p) (h : x.size ≤ n) (k : y.size ≤ n)
    (e : key x h = key y k) : x.rel y := by
  have hx : Code x (key x h) := (encode x h).choose_spec
  rw [e] at hx
  obtain ⟨d,hd,ed⟩ := hx
  obtain ⟨u,hu,eu⟩ := (encode y k).choose_spec
  exact decode hd hu (ed.trans eu.symm)

end SocketCode
#print axioms SocketCode.decode

end
end SCG.Hardy
