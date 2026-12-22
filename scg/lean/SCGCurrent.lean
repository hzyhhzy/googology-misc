import SCGInter

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
def Sym (G : Graph V) (x : Dart V → Bit) := ∀ p, x (G.mate p) = x p

def charge (x : Dart V → Bit) (v : V) := ∑ i, x (v,i)
def EvenOn (x : Dart V → Bit) (s : Set V) := ∀ v ∈ s, charge x v = 0

theorem Sym.add (h : G.Sym x) (k : G.Sym y) : G.Sym (x+y) := by
  intro p
  simp [h p,k p]

theorem Sym.mul (h : G.Sym x) (k : G.Sym y) : G.Sym (x*y) := by
  intro p
  simp [h p,k p]

@[simp] theorem charge_add (x y : Dart V → Bit) (v : V) :
    charge (x+y) v = charge x v + charge y v := by simp [charge,sum_add_distrib]

theorem charge_eq (x : Dart V → Bit) (v : V) :
    charge x v = x (v,0) + x (v,1) + x (v,2) := by
  have e : (univ : Finset Slot) = {0,1,2} := by decide
  rw [charge,e,sum_insert (by decide),sum_insert (by decide),sum_singleton,add_assoc]

def pulse {A : Type} (a b : A) : Bit := if b = a then 1 else 0

@[simp] theorem pulse_self {A : Type} (a : A) : pulse a a = 1 := if_pos rfl

theorem pulse_off {A : Type} {a b : A} (d : b ≠ a) : pulse a b = 0 := if_neg d

@[simp] theorem charge_pulse (p : Dart V) (v : V) :
    charge (pulse p) v = pulse p.1 v := by
  obtain ⟨w,i⟩ := p
  by_cases e : v = w
  · subst w
    simp [charge,pulse]
  simp [charge,pulse,e]

def wireBit (G : Graph V) (p : Dart V) := pulse p + pulse (G.mate p)

theorem wire_sym (G : Graph V) (p : Dart V) : G.Sym (G.wireBit p) := by
  intro q
  have e : G.mate q = p ↔ q = G.mate p := by
    conv_lhs => rw [← G.flip.injective.eq_iff,flip_flip]
  by_cases h : q = p <;> by_cases k : q = G.mate p <;>
    simp only [wireBit,Pi.add_apply,pulse,e,G.flip.injective.eq_iff] <;> split_ifs <;> rfl

@[simp] theorem charge_wire (G : Graph V) (p : Dart V) (v : V) :
    charge (G.wireBit p) v = pulse p.1 v + pulse (G.mate p).1 v := by simp [wireBit]

theorem wire_off (l : q ≠ p) (m : q ≠ G.mate p) : G.wireBit p q = 0 := by
  simp [wireBit,pulse_off l,pulse_off m]

structure Signal (G : Graph V) (s : Set V) (u v : V) (x : Dart V → Bit) : Prop where
  symm : G.Sym x
  inside : ∀ p, p.1 ∉ s → x p = 0
  ends : ∀ w, charge x w = pulse u w + pulse v w

theorem Signal.trans (a : G.Signal s u v x) (b : G.Signal s v w y) :
    G.Signal s u w (x+y) := by
  refine ⟨a.symm.add b.symm,fun p k => by simp [a.inside _ k,b.inside _ k],?_⟩
  intro z
  rw [charge_add,a.ends,b.ends,← add_assoc,add_assoc (pulse u z),twice,add_zero]

theorem connect (g : Joined G.Adj s) (l : u ∈ s) (r : v ∈ s) :
    ∃ x, G.Signal s u v x := by
  apply g.go (fun z => ∃ x, G.Signal s u z x) _ u l _ v r
  · intro i m j n e h
    obtain ⟨x,k⟩ := h
    obtain ⟨a,eq⟩ := e
    refine ⟨_,k.trans (y := G.wireBit (i,a)) ⟨G.wire_sym _,?_,?_⟩⟩
    · intro p no
      apply wire_off
      · rintro rfl; exact no m
      rintro rfl
      exact no (eq.symm ▸ n)
    · intro z
      rw [charge_wire,eq]
  · exact ⟨0,fun _ => rfl,fun _ _ => rfl,fun _ => by simp [charge]⟩

variable [Fintype V]

theorem parity (reg : G.Full) (h : G.Sym x) (s : Set V) :
    ∑ v ∈ univ.filter (· ∈ s), charge x v = ∑ p ∈ G.rim s, x p := by
  let T := univ.filter (fun p : Dart V => p.1 ∈ s ∧ (G.mate p).1 ∈ s)
  have k : ∑ p ∈ T, x p = 0 := by
    apply sum_involution (fun p _ => G.mate p)
    · intro p _
      rw [h p,twice]
    · exact fun p _ _ => reg.used p
    · intro p m
      simpa [T,and_comm] using m
    exact fun p _ => G.flip p
  have d : Disjoint T (G.rim s) := disjoint_left.mpr fun _ m n =>
    (mem_rim.mp n).2 (mem_filter.mp m).2.2
  have e : T ∪ G.rim s = univ.filter (fun p : Dart V => p.1 ∈ s) := by
    ext p
    simp [T,Out,← and_or_left]
    exact fun _ => em _
  rw [← zero_add (∑ p ∈ G.rim s, x p),← k,← sum_union d,e,sum_filter,sum_filter,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  by_cases g : i ∈ s <;> simp [g,charge]

#print axioms connect
#print axioms parity

end
end SCG.Graph
