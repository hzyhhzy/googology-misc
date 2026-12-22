import SCGFabricFull

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {X Y : Type} [Fintype X] [Fintype Y] {n r t : ℕ} {a : X → V} {b : Y → V}

/-- n disjoint connected sets. Each set contains many points
of each of the two specified blocks. -/
structure Cable (G : Graph V) (a : X → V) (b : Y → V) (n r t : ℕ) where
  part : Fin n → Set V
  link : ∀ i, Joined G.Adj (part i)
  apart : ∀ {i j v}, v ∈ part i → v ∈ part j → i = j
  left : ∀ i, r < mass (a ⁻¹' part i)
  right : ∀ i, t < mass (b ⁻¹' part i)

namespace Cable

def symm (c : G.Cable a b n r t) : G.Cable b a n t r :=
  ⟨c.part,c.link,c.apart,c.right,c.left⟩

def weaken (c : G.Cable a b n r t) {m u v : ℕ} (i : m ≤ n) (j : u ≤ r) (k : v ≤ t) :
    G.Cable a b m u v where
  part l := c.part (Fin.castLE i l)
  link _ := c.link _
  apart x y := Fin.ext (congrArg (@Fin.val n) (c.apart x y))
  left _ := j.trans_lt (c.left _)
  right _ := k.trans_lt (c.right _)

variable [Fintype V] {s : Set V}

theorem cost (c : G.Cable a b n r t) (l : mass (a ⁻¹' s)ᶜ ≤ r)
    (e : mass (b ⁻¹' s) ≤ t) : n ≤ G.width s := by
  have pay (i : Fin n) : ∃ p : G.Crossing s, p.val.1 ∈ c.part i := by
    obtain ⟨v,g,x⟩ := mass.witness (l.trans_lt (c.left i))
    obtain ⟨w,h,y⟩ := mass.witness (e.trans_lt (c.right i))
    obtain ⟨p,a,q,_,⟨k,u⟩,p1,q1⟩ :=
      (c.link i).across (P := (· ∈ s)) g h (not_not.mp x) y
    exact ⟨⟨(p,k),p1,by rwa [u]⟩,a⟩
  choose f hf using pay
  have inj : Function.Injective f := by
    intro i j a
    have h := hf i
    rw [a] at h
    exact c.apart h (hf j)
  exact (Fintype.card_fin _).symm.le.trans
    ((Fintype.card_le_of_injective f inj).trans_eq (G.crossing_card s))

theorem pass (c : G.Cable a b n r t) {s : Set V} (e : G.width s < n)
    (w : Tight G n t b) (l : mass (a ⁻¹' s)ᶜ ≤ r) : mass (b ⁻¹' s)ᶜ ≤ t :=
  (w _ e.le).resolve_left fun h => not_le.mpr e (c.cost l h)

theorem transfer [Fintype W] (c : G.Cable a b n r t) (g : Routing G H f) {s : Set W}
    (l : mass ((f ∘ a) ⁻¹' s)ᶜ ≤ r) (e : mass ((f ∘ b) ⁻¹' s) ≤ t) : n ≤ H.width s :=
  (c.cost (s := f ⁻¹' s) l e).trans (g.width_le _)

#print axioms transfer
end Cable

end
end SCG.Graph
