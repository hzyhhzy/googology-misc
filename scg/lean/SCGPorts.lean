import SCGFork

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W}
  {s : Set V} {x y z : V} {n m : ℕ} {p q r : Dart V}
variable {c : Minor G.Adj H.Adj} {a b e : Dart W}

/-- Choose one physical edge per source edge, and a shortest three-way fork
within every branch set. Empty slots are harmless dummy terminals. -/
structure Ports (c : Minor G.Adj H.Adj) where
  simple : G.Simple
  out : Dart V → Dart W
  inside : ∀ p, (out p).1 ∈ c.part p.1
  flip : ∀ p, G.Used p → H.mate (out p) = out (G.mate p)
  fork : ∀ v, Fork H (c.part v) (fun i => out (v,i))

theorem ports_exists [Fintype V] (h : G.Simple) (c : Minor G.Adj H.Adj) :
    Nonempty (Ports c) := by
  have per (p : Dart V) : ∃ a : Dart W, a.1 ∈ c.part p.1 ∧
      (G.Used p → (H.mate a).1 ∈ c.part (G.mate p).1) := by
    by_cases u : G.Used p
    · obtain ⟨x,hx,y,hy,i,rfl⟩ := c.edge_of_ne (x := p.1) (y := (G.mate p).1)
        ⟨p.2,rfl⟩ (h.noLoop _ u).symm
      exact ⟨(x,i),hx,fun _ => hy⟩
    obtain ⟨x,hx⟩ := (c.connected p.1).some
    exact ⟨(x,0),hx,fun e => (u e).elim⟩
  choose raw a b using per
  let f := Fintype.equivFin V
  let pick := fun p : Dart V => if f (G.mate p).1 < f p.1 then H.mate (raw (G.mate p)) else raw p
  have atP (p : Dart V) : (pick p).1 ∈ c.part p.1 := by
    unfold pick
    split
    · next l =>
      have u : G.Used p := fun e => lt_irrefl _ ((congrArg (fun x : Dart V => f x.1) e) ▸ l)
      simpa only [flip_flip] using b (G.mate p) ((G.used_mate _).mpr u)
    exact a _
  refine ⟨⟨h,pick,atP,?_,fun v => Classical.choice (fork_exists (c.connected v)
    (fun i => atP (v,i)))⟩⟩
  intro p u
  have d := f.injective.ne (h.noLoop _ u)
  rcases lt_or_gt_of_ne d with l|l <;> simp [pick,l,l.asymm]

namespace Ports
variable (t : Ports c)

def base (v : V) := (t.fork v).centre

theorem atBase (v : V) : t.base v ∈ c.part v := (t.fork v).at_centre

theorem inj : Function.Injective t.base := by
  intro v w h
  exact c.apart (t.atBase v) (h.symm ▸ t.atBase w)

theorem outside (h : G.Used p) : (H.mate (t.out p)).1 ∉ c.part p.1 := by
  rw [t.flip p h]
  exact fun k => t.simple.noLoop p h (c.apart (t.inside _) k)

theorem port_inj (h : G.Used p) (k : G.Used q) (e : t.out p = t.out q) : p = q := by
  have r := t.inside q
  rw [← e] at r
  have r' := t.inside (G.mate q)
  rw [← t.flip q k,← e,t.flip p h] at r'
  have d := c.apart (t.inside p) r
  have d' := c.apart (t.inside (G.mate p)) r'
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := q
  obtain rfl : x = y := d
  exact Prod.ext rfl (t.simple.noParallel x i j h k d')

def leg (p : Dart V) : Leg H (c.part p.1) (t.base p.1) (t.out p) := (t.fork p.1).leg p.2

def Forward (a : Dart W) (p : Dart V) : Prop := G.Used p ∧ (t.leg p).Has a

end Ports

end
end SCG.Graph
