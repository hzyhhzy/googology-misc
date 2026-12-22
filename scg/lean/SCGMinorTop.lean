import SCGPortsMeet

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W}
  {s : Set V} {x y z : V} {n m : ℕ} {p q r : Dart V}
variable {c : Minor G.Adj H.Adj} {a b e : Dart W}

namespace Ports
variable {t : Ports c}

theorem Reverse.same (h : t.Reverse a p) (k : t.Reverse b p) (e : a.1 = b.1) : a = b := by
  have f := (h.1.2.next h.2).2
  have g := (k.1.2.next k.2).2
  rw [flip_flip,e] at f
  rw [flip_flip] at g
  have r := Nat.add_right_cancel (f.symm.trans g)
  obtain ⟨i,d,v⟩ := h.1.2
  obtain ⟨j,l,w⟩ := k.1.2
  rw [← v,← w,(t.leg _).index d,(t.leg _).index l] at r
  exact H.flip.injective (v.symm.trans ((congrArg _ r).trans w))

namespace Runs

theorem rev (h : t.Runs a p) : t.Runs (H.mate a) (G.mate p) := by
  rcases h with h|h
  · by_cases e : a = t.out p
    · rw [e,t.flip p h.1]
      exact Or.inl ⟨(G.used_mate p).mpr h.1,(t.leg _).ends⟩
    right
    simpa only [Reverse,flip_flip] using And.intro h e
  exact Or.inl h.1

theorem unique (h : t.Runs a p) (k : t.Runs a q) : p = q := by
  rcases h with h|h <;> rcases k with k|k
  · exact h.unique k
  · exact (h.no_back k.1 k.2).elim
  · exact (k.no_back h.1 h.2).elim
  exact G.flip.injective (h.1.unique k.1)

theorem used (h : t.Runs a p) : H.Used a ∧ G.Used p := by
  have g := h.elim (fun d => d.1) (fun d => (G.used_mate p).mp d.1.1)
  refine ⟨fun e => ?_,g⟩
  have k := h.rev
  rw [e] at k
  exact g (k.unique h)

theorem same (h : t.Runs a p) (k : t.Runs b p) (e : a.1 = b.1) : a = b := by
  have d := t.simple.noLoop p h.used.2
  rcases h with h|h <;> rcases k with k|k
  · exact h.2.same k.2 e
  · exact (d (c.apart k.src (e ▸ h.src : b.1 ∈ c.part p.1))).elim
  · exact (d (c.apart h.src (e.symm ▸ k.src : a.1 ∈ c.part p.1))).elim
  exact h.same k e

theorem branch (t : Ports c) (v : V) (p : Dart V) :
    (∃ i, t.Runs (t.base v,i) p) ↔ p.1 = v ∧ G.Used p := by
  constructor
  · rintro ⟨i,h|h⟩
    · exact ⟨c.apart h.src (t.atBase _),h.1⟩
    exact (h.away (congrArg t.base (c.apart (t.atBase _) h.src))).elim
  · rintro ⟨rfl,u⟩
    obtain ⟨i,h⟩ := (t.leg p).first
    exact ⟨i,Or.inl ⟨u,h⟩⟩

theorem turn {w : W} {i : Slot} (hw : w ∉ Set.range t.base) (h : t.Runs (w,i) p) :
    ∃ j, t.Runs (w,j) (G.mate p) := by
  rcases h with h|h
  · obtain ⟨q,k,v⟩ := h.back (fun e => hw ⟨_,e.symm⟩)
    have r : t.Runs (H.mate q) (G.mate p) := (show t.Runs q p from Or.inl k).rev
    exact ⟨_,show t.Runs (w,(H.mate q).2) (G.mate p) from
      (show H.mate q = (w,(H.mate q).2) from Prod.ext v rfl) ▸ r⟩
  · obtain ⟨⟨u,j⟩,k,e⟩ := h.1.go h.2
    rw [flip_flip] at e
    obtain rfl : u = w := e.symm
    exact ⟨j,Or.inl k⟩

end Runs

def routing (t : Ports c) : Routing G H t.base where
  inj := t.inj
  arc := t.Runs
  used h := h.used
  unique h k := h.unique k
  distinct h k := congrArg Prod.snd (h.same k rfl)
  reverse h := h.rev
  branch := Runs.branch t
  turn := Runs.turn

end Ports

theorem Simple.top [Fintype V] (h : G.Simple) (c : Minor G.Adj H.Adj) : G.Top H := by
  obtain ⟨t⟩ := ports_exists h c
  exact ⟨_,⟨t.routing⟩⟩

theorem Simple.top_iff_minor [Fintype V] [Fintype W] (h : G.Simple) :
    G.Top H ↔ Nonempty (Minor G.Adj H.Adj) :=
  ⟨by rintro ⟨_,⟨r⟩⟩; exact ⟨r.contract⟩,by rintro ⟨r⟩; exact h.top r⟩

#print axioms Simple.top_iff_minor

end
end SCG.Graph
