import SCGWire

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}

variable [Fintype V] [Fintype W]

/-- Numbering the external wires, without orienting internal wires. -/
structure Number (G : Graph V) [Fintype V] (s : Set V) where
  port : Set (Dart V) → ℕ
  lt : ∀ {e}, e ∈ G.border s → port e < G.width s
  inj : Set.InjOn port (G.border s)
  cover : ∀ i, i < G.width s → ∃ e ∈ G.border s, port e = i

def rimEquiv (G : Graph V) (s : Set V) : ↥(G.rim s) ≃ ↥(G.border s) :=
  Equiv.ofBijective (fun p => ⟨G.line p.val,(mem_rim.mp p.property).in_border⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext ((mem_rim.mp i.property).unique (mem_rim.mp j.property)
        (congrArg Subtype.val h))
    rintro ⟨e,p,h,rfl⟩
    exact ⟨⟨p,mem_rim.mpr h⟩,rfl⟩)

def numbered (G : Graph V) (s : Set V) : Number G s := by
  let a : ↥(G.border s) ≃ Fin (G.width s) :=
    (G.rimEquiv s).symm.trans ((Fintype.equivFin _).trans (finCongr (Fintype.card_coe _)))
  refine ⟨fun e => if h : e ∈ G.border s then (a ⟨e,h⟩).val else 0,?_,?_,?_⟩
  · intro e h
    rw [dif_pos h]
    exact (a _).isLt
  · intro e h d k l
    simp only [dif_pos h,dif_pos k] at l
    exact congrArg Subtype.val (a.injective (Fin.ext l))
  intro i l
  let r := a.symm ⟨i,l⟩
  exact ⟨r.val,r.property,(dif_pos r.property).trans (congrArg Fin.val (a.apply_symm_apply _))⟩

namespace Number
variable (l : Number G s)

def flip : Number G sᶜ where
  port := l.port
  lt := by rw [width_compl,border_compl]; exact l.lt
  inj := by rw [border_compl]; exact l.inj
  cover := by rw [width_compl,border_compl]; exact l.cover

include l in
theorem four {c : Set (Dart V)} (n : G.width s ≤ 3)
    (he : e ∈ G.border s) (hd : d ∈ G.border s) (ha : a ∈ G.border s)
    (hc : c ∈ G.border s) (ed : e ≠ d) (ac : a ≠ c) :
    e = a ∨ e = c ∨ d = a ∨ d = c := by
  by_contra! u
  have ne {i j} (v : i ∈ G.border s) (w : j ∈ G.border s) (h : i ≠ j) : l.port i ≠ l.port j :=
    fun m => h (l.inj v w m)
  have := ne he hd ed
  have := ne ha hc ac
  have := ne he ha u.1
  have := ne he hc u.2.1
  have := ne hd ha u.2.2.1
  have := ne hd hc u.2.2.2
  have := l.lt he
  have := l.lt hd
  have := l.lt ha
  have := l.lt hc
  omega

end Number

end
end SCG.Graph
