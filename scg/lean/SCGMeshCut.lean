import SCGMesh

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
variable {X I : Type} {f : X → V} {π : X → I} {s : Set V}

def broken (π : X → I) (f : X → V) (s : Set V) : Set I :=
  {i | ∃ x y, π x = i ∧ π y = i ∧ f x ∈ s ∧ f y ∉ s}

theorem agree {x y : X} (e : π x = π y) (h : π x ∉ broken π f s) :
    f x ∈ s ↔ f y ∈ s :=
  ⟨fun u => by_contradiction fun v => h ⟨x,y,rfl,e.symm,u,v⟩,
   fun u => by_contradiction fun v => h ⟨y,x,e.symm,rfl,u,v⟩⟩

variable [Fintype V]

theorem count_broken [Fintype I] (m : Function.Injective f)
    (h : ∀ i, Joined G.Adj (f '' {x | π x = i})) : mass (broken π f s) ≤ G.width s := by
  let T := broken π f s
  have w (i : T) : ∃ p : G.Crossing s, ∃ x, f x = p.val.1 ∧ π x = i.val := by
    obtain ⟨x,y,t,u,l,r⟩ := i.property
    obtain ⟨a,⟨b,k,n⟩,c,_,⟨z,e⟩,g,o⟩ :=
      (h i.val).across (P := (· ∈ s)) ⟨x,t,rfl⟩ ⟨y,u,rfl⟩ l r
    exact ⟨⟨(a,z),g,by rwa [e]⟩,b,n,k⟩
  choose p x hp hx using w
  have inj : Function.Injective p := by
    intro i j eq
    have u : x i = x j := m (by rw [hp,hp,eq])
    exact Subtype.ext ((hx i).symm.trans ((congrArg π u).trans (hx j)))
  rw [← mass.subtype,← crossing_card]
  exact Fintype.card_le_of_injective p inj

def horizontal (p : Site n) := p.1.1
def verticalIndex (p : Site n) := p.1.2

theorem count_cells {s : Set (Site n)} {R T : Set (Fin n)}
    (h : ∀ x ∈ s, horizontal x ∈ R ∧ verticalIndex x ∈ T) :
    mass s ≤ mass R * mass T * 4 := by
  let f : ↥s → (↥R × ↥T) × Corner := fun x =>
    ((⟨_,(h _ x.property).1⟩,⟨_,(h _ x.property).2⟩),x.val.2)
  have inj : Function.Injective f := by
    intro a b e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    obtain ⟨l,r⟩ := Prod.mk.inj u
    exact Subtype.ext (Prod.ext (Prod.ext (congrArg Subtype.val l) (congrArg Subtype.val r)) v)
  have a := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_prod,Fintype.card_prod,show Fintype.card Corner = 4 by simp [Corner],
    mass.subtype,mass.subtype,mass.subtype] at a

def allowance (k : ℕ) := k * k * 4

variable {a : Site n → V} {k : ℕ}

theorem Mesh.tight (m : Mesh G a) (size : k < n) : Tight G k (allowance k) a := by
  intro s w
  let R := broken horizontal a s
  let T := broken verticalIndex a s
  have h : mass R ≤ k := (count_broken (π := horizontal) m.inj m.rows).trans w
  have g : mass T ≤ k := (count_broken (π := verticalIndex) m.inj m.cols).trans w
  have z : n = mass (Set.univ : Set (Fin n)) := by simp
  obtain ⟨i,_,u⟩ := mass.witness (h.trans_lt (size.trans_eq z))
  obtain ⟨j,_,v⟩ := mass.witness (g.trans_lt (size.trans_eq z))
  let x : Site n := ((i,j),0)
  have small (p : Site n) (b : ¬(a p ∈ s ↔ a x ∈ s)) : horizontal p ∈ R ∧ verticalIndex p ∈ T := by
    constructor
    · by_contra no
      let y : Site n := ((p.1.1,j),0)
      exact b ((agree (π := horizontal) (x := p) (y := y) rfl no).trans
        (agree (π := verticalIndex) (x := y) (y := x) rfl v))
    by_contra no
    let y : Site n := ((i,p.1.2),0)
    exact b ((agree (π := verticalIndex) (x := p) (y := y) rfl no).trans
      (agree (π := horizontal) (x := y) (y := x) rfl u))
  have l : mass R * mass T * 4 ≤ allowance k :=
    Nat.mul_le_mul_right 4 (Nat.mul_le_mul h g)
  by_cases b : a x ∈ s
  · exact Or.inr ((count_cells (s := (a ⁻¹' s)ᶜ) (fun p e => small p (fun t => e (t.mpr b)))).trans l)
  exact Or.inl ((count_cells (s := a ⁻¹' s) (fun p e => small p (fun t => b (t.mp e)))).trans l)

#print axioms Mesh.tight

end Cylinder

end
end SCG.Graph
