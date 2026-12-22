import SCGFan

namespace SCG.Graph
noncomputable section
variable {W X : Type} {H : Graph W} {K : Graph X} {π : W → X} {g : X → W}

namespace Torso

/-- A fan with a prescribed centre in every part. -/
structure Arms (t : Torso H K π) (g : X → W) where
  fan : ∀ x, Fan H (fiber π x) (g x)
  onto : ∀ p, ∃ q, t.wire q p

theorem arms [Fintype W] (t : Torso H K π) (l : H.Linked 3)
    (hg : Function.RightInverse g π) (diff : ∀ x, ∃ w, π w ≠ x) : Nonempty (t.Arms g) := by
  classical
  have ex (x : X) : Nonempty (Fan H (fiber π x) (g x)) := by
    obtain ⟨w,u⟩ := diff x
    exact l.fan (hg x) (y := w) u (t.width x)
  refine ⟨⟨fun x => Classical.choice (ex x),?_⟩⟩
  rintro ⟨x,i⟩
  obtain ⟨w,u⟩ := diff x
  have eq : H.width (fiber π x) = 3 := (t.width _).antisymm
    (l.side (x := g x) (y := w) (hg x) u)
  rw [← crossing_card] at eq
  choose f hf using fun q : H.Crossing (fiber π x) => t.cover q.property
  have inj : Function.Injective f := by
    intro r s h
    have m := hf r
    rw [h] at m
    exact Subtype.ext (t.unique m (hf _))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,eq.trans (Fintype.card_fin _).symm⟩
  obtain ⟨q,e⟩ := bij.2 i
  exact ⟨q.val,e ▸ hf q⟩

namespace Arms
variable {t : Torso H K π} {b : t.Arms g} {q r : Dart W} {p m : Dart X}

def Forward (b : t.Arms g) (q : Dart W) (p : Dart X) : Prop :=
  ∃ z, (b.fan p.1).Lead q z ∧ t.wire z p

theorem right (b : t.Arms g) (v : X) : π (g v) = v := (b.fan v).start

theorem full (b : t.Arms g) : K.Full := by
  intro p
  obtain ⟨q,h⟩ := b.onto p
  exact fun e => (t.out h).2 ((show π (H.mate q).1 = (K.mate p).1 from
    (t.out (t.reverse h)).1).trans e)

namespace Forward
theorem src (h : b.Forward q p) : π q.1 = p.1 := by
  obtain ⟨z,u,_⟩ := h
  exact u.src

theorem pos (h : b.Forward q p) : (b.fan (π q.1)).u q = 1 := by
  rw [h.src]
  obtain ⟨z,u,_⟩ := h
  exact u.pos

theorem unique (h : b.Forward q p) (k : b.Forward q m) : p = m := by
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := m
  obtain rfl : x = y := h.src.symm.trans k.src
  obtain ⟨z,u,a⟩ := h
  obtain ⟨w,v,d⟩ := k
  obtain rfl := u.unique v
  exact t.same a d

theorem cross (h : b.Forward q p) (e : π (H.mate q).1 ≠ π q.1) : t.wire q p := by
  rw [h.src] at e
  obtain ⟨z,u,a⟩ := h
  obtain rfl := u.ends e
  exact a

theorem from_wire (b : t.Arms g) (h : t.wire q p) : b.Forward q p :=
  ⟨q,.out (t.out h),h⟩

theorem at_start [Finite W] (b : t.Arms g) (p : Dart X) :
    ∃ i, b.Forward (g p.1,i) p := by
  obtain ⟨q,h⟩ := b.onto p
  obtain ⟨i,k⟩ := (b.fan p.1).from_root (t.out h)
  exact ⟨i,_,k,h⟩

theorem dist_start [Finite W] {i j : Slot} (h : b.Forward (g p.1,i) p)
    (k : b.Forward (g p.1,j) p) : i = j := by
  obtain ⟨x,l⟩ := p
  choose f hf using fun r => at_start b (x,r)
  have inj : Function.Injective f := by
    intro r s eq
    have a := hf r
    rw [eq] at a
    exact congrArg Prod.snd (a.unique (hf s))
  obtain ⟨i',rfl⟩ := Finite.surjective_of_injective inj i
  obtain ⟨j',rfl⟩ := Finite.surjective_of_injective inj j
  exact congrArg f (congrArg Prod.snd (((hf i').unique h).trans (k.unique (hf j'))))

theorem same [Finite W] (h : b.Forward q p) (k : b.Forward r p) (e : q.1 = r.1) : q = r := by
  by_cases c : q.1 = g p.1
  · obtain ⟨u,i⟩ := q
    obtain ⟨v,j⟩ := r
    obtain rfl : u = v := e
    change u = g p.1 at c
    subst u
    exact Prod.ext rfl (dist_start h k)
  obtain ⟨z,u,_⟩ := h
  obtain ⟨w,v,_⟩ := k
  exact (b.fan _).same u.src c e (u.pos.trans v.pos.symm) (by rw [u.pos]; decide)

theorem turn (h : b.Forward q p) (e : q.1 ≠ g p.1) :
    ∃ r, b.Forward r p ∧ (H.mate r).1 = q.1 := by
  obtain ⟨z,u,d⟩ := h
  obtain ⟨r,k,m⟩ := u.prev e
  exact ⟨r,⟨z,k,d⟩,m⟩

theorem through (h : b.Forward q p) (e : π (H.mate q).1 = π q.1) :
    ∃ r, b.Forward r p ∧ r.1 = (H.mate q).1 := by
  have w : (H.mate q).1 ∈ fiber π p.1 := e.trans h.src
  obtain ⟨z,u,d⟩ := h
  obtain ⟨r,k,m⟩ := u.through w
  exact ⟨r,⟨z,m,d⟩,k⟩

end Forward
end Arms
end Torso
end
end SCG.Graph
