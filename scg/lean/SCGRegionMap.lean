import SCGAlign

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}

open Incidence
variable [Fintype V] [Fintype W]

structure RegionMap (G : Graph V) [Fintype V] (s : Set V) (I : Type) where
  tag : V → I
  top : Number G s
  leg : ∀ i, Number G (zoneOf s tag i)
  size : G.width s ≤ 3
  small : ∀ i, G.width (zoneOf s tag i) ≤ 3
  joined : ∀ i, Joined G.Adj (zoneOf s tag i)

abbrev Socket (I : Type) := Option I × Slot

namespace RegionMap

variable (C : RegionMap G s I)

abbrev base := G.group s C.tag

def block : Option I → Set V
  | none => s
  | some i => zoneOf s C.tag i

def idx : ∀ z : Option I, Number G (C.block z)
  | none => C.top
  | some i => C.leg i

theorem limit (i) : G.width (C.block i) ≤ 3 := by
  cases i
  · exact C.size
  · exact C.small _

def atWire (w : Socket I) (e : Set (Dart V)) :=
  e ∈ G.border (C.block w.1) ∧ (C.idx w.1).port e = w.2.val

def table (u v : Socket I) := ∃ e, C.atWire u e ∧ C.atWire v e

variable {C} {w v : Socket I}

theorem only (h : C.atWire w e) (k : C.atWire w d) : e = d :=
  (C.idx _).inj h.1 k.1 (h.2.trans k.2.symm)

theorem outside (h : C.atWire w e) : e ∈ C.base.outer := by
  rcases w with ⟨_|i,j⟩
  · exact exterior h.1
  exact ⟨i,h.1⟩

theorem has (h : e ∈ C.base.outer) : ∃ w, C.atWire w e := by
  obtain ⟨i,k⟩ := h
  exact ⟨⟨some i,⟨_,lt_of_lt_of_le ((C.leg i).lt k) (C.small i)⟩⟩,k,rfl⟩

theorem here (h : C.atWire w e) : C.table w w := ⟨e,h,h⟩

theorem find (h : C.table w v) (k : C.atWire w e) : C.atWire v e := by
  obtain ⟨a,u,t⟩ := h
  exact only u k ▸ t

variable (C) (D : RegionMap H b I)

def matchWire (e : Set (Dart V)) := {g | ∃ w, C.atWire w e ∧ D.atWire w g}

variable {C D}

theorem copy (h : C.table = D.table) (a : C.atWire w e) : ∃ g, D.atWire w g := by
  have u := here a
  rw [h] at u
  obtain ⟨g,v,_⟩ := u
  exact ⟨g,v⟩

theorem single (h : C.table = D.table) (a : g ∈ C.matchWire D e)
    (d : Set (Dart W)) (k : d ∈ C.matchWire D e) : d = g := by
  obtain ⟨v,m,n⟩ := a
  obtain ⟨w,p,q⟩ := k
  exact only q (find (h ▸ (show C.table v w from ⟨e,m,p⟩)) n)

def sameCore (h : C.table = D.table) : Model C.base.core D.base.core id where
  point _ := trivial
  inj := Set.injOn_id _
  net := C.matchWire D
  lives := by
    rintro e g ⟨w,u,v⟩
    exact ⟨outside u,outside v⟩
  apart := by
    rintro e d g ⟨v,m,n⟩ ⟨w,p,q⟩
    exact single h.symm (show d ∈ D.matchWire C g from ⟨w,q,p⟩) _ ⟨v,n,m⟩
  joined := by
    intro e k
    obtain ⟨w,u⟩ := has (C := C) k
    obtain ⟨g,v⟩ := copy h u
    have r : g ∈ C.matchWire D e := ⟨w,u,v⟩
    have eq : C.matchWire D e = {g} := Set.Subset.antisymm
      (fun x a => single h r x a) (Set.singleton_subset_iff.mpr r)
    rw [eq]
    exact Joined.single g
  atPin := by
    intro i e _ u
    have k := pin_iff.mp u
    let w : Socket I := ⟨some i,⟨_,lt_of_lt_of_le ((C.leg i).lt k) (C.small i)⟩⟩
    have p : C.atWire w e := ⟨k,rfl⟩
    obtain ⟨g,v⟩ := copy h p
    exact ⟨g,⟨w,p,v⟩,pin_iff.mpr v.1⟩

theorem aligned (h : C.table = D.table) (i : Option I) :
    (C.idx i).Align (D.idx i) (sameCore h).net := by
  intro e d u v k
  exact ⟨⟨i,⟨_,lt_of_lt_of_le ((C.idx i).lt u) (C.limit i)⟩⟩,⟨u,rfl⟩,v,k.symm⟩

theorem transfer (h : C.table = D.table) (k : ∀ i, (C.leg i).Fits (D.leg i)) :
    ∃ f, ∃ m : Model (G.circuit s) (H.circuit b) f, C.top.Align D.top m.net := by
  obtain ⟨f,r,v⟩ := combine_cells D.joined D.small (sameCore h)
    (L := C.leg) (T := D.leg) (fun i => aligned h (some i)) k
  exact ⟨f,r,fun _ _ u l a => v (aligned h none u l a)⟩

#print axioms transfer

end RegionMap

end
end SCG.Graph
