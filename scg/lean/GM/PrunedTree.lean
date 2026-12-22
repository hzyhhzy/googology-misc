import GM.BlockGate

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
/-- Every exit of a nontrivial block consumes a different root neighbour. -/
def mark (G : SCG.Graph V) (r : V) (A : Set V) (d : Dart V) (i : Slot) : Prop :=
  (G.mate d).1 = N G r i ∨
    ∃ D, Gate G A d.1 (G.mate d).1 D ∧ near G (N G r i) D

theorem marked (p : Pruned G r A) (g : Sound G) (n : (block G A w).Nontrivial)
    (d : Dart V) (h : G.Out (block G A w) d) : ∃ i, mark G r A d i := by
  have e : G.Adj d.1 (G.mate d).1 := ⟨d.2,rfl⟩
  by_cases u : G.Adj r (G.mate d).1
  · obtain ⟨i,b⟩ := u
    exact ⟨i,Or.inl b.symm⟩
  have l : (G.mate d).1 ≠ r := by
    intro c
    rw [c] at e
    exact (p.low h.1.1).2 e.symm
  obtain ⟨D,b⟩ := get_gate h.1 (block_locked p g n h.1 ⟨l,u⟩ e) e h.2
  obtain ⟨i,m⟩ := b.forced p g
  exact ⟨i,Or.inr ⟨D,b,m⟩⟩

theorem mark_unique (p : Pruned G r A) (g : Sound G)
    (d e : Dart V) (i : Slot) (l : d.1 ∈ block G A w) (h : e.1 ∈ block G A w)
    (u : mark G r A d i) (v : mark G r A e i) : d = e := by
  have f (x : Dart V) (b : (G.mate x).1 = N G r i) :
      G.Adj (N G r i) x.1 := Adj.symm ⟨x.2,b⟩
  have z {d e : Dart V} (a : d.1 ∈ block G A w) (b : e.1 ∈ block G A w)
      (m : (G.mate d).1 = N G r i) {D}
      (r' : Gate G A e.1 (G.mate e).1 D) (q : near G (N G r i) D) : False := by
    obtain ⟨y,k,t⟩ := q
    obtain rfl := p.one i _ a.1 y (r'.sub k) (f _ m) t
    exact disjoint_left.mp (after_gate r' b) k a
  rcases u with u|⟨D,m,k⟩ <;> rcases v with v|⟨E,n,t⟩
  · exact g.eq_dart (p.one i _ l.1 _ h.1 (f _ u) (f _ v)) (u.trans v.symm)
  · exact (z l h u n t).elim
  · exact (z h l v m k).elim
  obtain ⟨a,b,y⟩ := k
  obtain ⟨c,o,x⟩ := t
  obtain rfl := p.one i a (m.sub b) c (n.sub o) y x
  obtain ⟨q,r⟩ := gate_unique p.join m n l h b o
  exact g.eq_dart q r

theorem Pruned.single (p : Pruned G r A) (g : Sound G) (w : V) :
    (block G A w).Subsingleton := by
  by_contra n
  have u := Set.not_subsingleton_iff.mp n
  have d : G.width (block G A w) ≤ 3 :=
    width_three (marked p g u) (fun d e i b c => mark_unique p g d e i b.1 c.1)
  have s := (g.cyclic _ d).resolve_left n
  exact g.ne r 0 (s (show N G r 0 ∉ block G A w from fun a => far p.low (adj _ _ _) a.1)
    (show r ∉ block G A w from fun a => away p.low a.1))

theorem Pruned.gate (p : Pruned G r A) (g : Sound G)
    (a : x ∈ A) (b : y ∈ A) (d : G.Adj x y) : ∃ D, Gate G A x y D :=
  get_gate (member a) b d (fun c => g.diff d (p.single g x (member a) c))

#print axioms Pruned.gate

end Cubic

end
end SCG.GMT
