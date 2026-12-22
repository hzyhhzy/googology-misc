import SCGGateBuild
import SCGPalette

/-! The middle rung is intrinsic. Its endpoints can be exchanged, which
is harmless for either type of low-arity join. -/
namespace SCG.Graph
noncomputable section
namespace Drum
open Pattern
variable {A : Type}
namespace Palette
variable (D : Palette A)

def center (a : A) : Fin D.n := ⟨D.mid a,by have := (D.layout a).stripe.room; omega⟩

theorem at_center (a : A) (b : Bool) :
    xport (D.layout a).perm b (D.center a) = D.center a :=
  (D.layout a).stripe.fix' b (by simp [center]; omega)

def rung (a : A) : Gate (D.control a) where
  pin b := (D.center a,b)
  line := ⟨2,by rw [control,edge2,D.at_center]; rfl⟩

theorem deep (a : A) (x : D.Space a) :
    (D.control a).Depth (D.mid a) x ↔ x.1 = D.center a := by
  obtain ⟨i,b⟩ := x
  rw [control,(D.layout a).stripe.depth]
  simp only [center,Fin.ext_iff]
  omega

theorem central (a : A) (x : D.Space a) (k : D.mid a ≤ x.1.val + 1) :
    Reserved D.kit a x := by
  unfold Reserved
  have z : D.ports + 1 < x.1.val := by unfold mid at k; omega
  constructor
  · intro h
    have e : x.1.val = 0 := congrArg (fun y : D.Space a => y.1.val) h
    omega
  · intro j _ h
    have e : x.1.val = min j D.ports + 1 := congrArg (fun y : D.Space a => y.1.val) h
    omega

theorem central_near (a : A) (b : Bool) (x : D.Space a)
    (h : (D.control a).Adj ((D.rung a).pin b) x) : Reserved D.kit a x := by
  apply D.central
  obtain ⟨i,c⟩ := x
  change (graph (D.layout a).perm).Adj (D.center a,b) (i,c) at h
  have z := (D.layout a).stripe.room
  rcases (adj ..).mp h with ⟨n,_⟩|⟨e,_⟩
  · have m : D.mid a ≠ 0 := by unfold mid; omega
    have w : D.mid a + 1 < D.n := by omega
    rcases n with rfl|rfl <;> simp [center,next,prev,m,w] <;> omega
  rw [D.at_center] at e
  subst i
  simp [center]

theorem rung_rigid (a b : A) {g : D.Space a → D.Space b}
    (k : Routing (D.control a) (D.control b) g) :
    Gate.Rigid (D.rung a) (D.rung b) g := by
  obtain rfl : a = b := D.reflects ⟨g,⟨k⟩⟩
  have onto := Finite.surjective_of_injective k.inj
  apply Gate.rigid k onto (D.kit.full a)
  intro c
  obtain ⟨⟨i,u⟩,e⟩ := onto ((D.rung a).pin c)
  have l : (D.control a).Depth (D.mid a) (g (i,u)) := by
    rw [e,D.deep]
    rfl
  have v : i = D.center a := (D.deep _ (i,u)).mp ((k.depth onto (D.kit.full _) _ _).mp l)
  subst i
  exact ⟨u,e⟩

def marked (tag : A → Prop) : Marked D.kit tag where
  edge a _ := D.rung a
  pin a _ b := D.central a _ (by change D.mid a ≤ D.mid a + 1; omega)
  close a _ := D.central_near a
  rigid a b _ _ _ := D.rung_rigid a b

#print axioms marked
end Palette
end Drum
end
end SCG.Graph
