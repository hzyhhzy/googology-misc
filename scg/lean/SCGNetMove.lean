import SCGNetSocket

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
variable {J M : Type} {Y : J → Type} [∀ j, Fintype (Y j)]
  {e : Net M Y} {f : d.Pt → e.Pt} {m : M}

variable {p : I → J}

def Move (d : Net L X) (e : Net M Y) (f : d.Pt → e.Pt) (p : I → J) :=
  ∀ i, e.InPart (f ∘ d.atV i) (p i)

def image (d : Net L X) (e : Net M Y) (f : d.Pt → e.Pt) (p : I → J) (i : I) :=
  e.chart (p i) ∘ (f ∘ d.atV i)

theorem Move.eq (h : d.Move e f p) (i : I) (x : X i) :
    f (d.atV i x) = e.atV (p i) (d.image e f p i x) := h i x

theorem Move.home (h : d.Move e f p) (i : I) (x : X i) :
    e.home (f (d.atV i x)) = p i := by rw [h.eq]; rfl

theorem Move.side (h : d.Move e f p) (i : I) (x : X i) (m : M) :
    f (d.atV i x) ∈ e.far m ↔ p i ∈ e.side m := by rw [h.eq]; exact far_at ..

variable [Fintype I] [Fintype L] [Fintype J] [Fintype M]

theorem move (a : Routing d.graph e.graph f) : ∃ p, d.Move e f p :=
  ⟨fun i => e.home (f (d.atV i (d.witness i))),fun i =>
    single_part ((d.lift i).comp a) (d.linked i) (d.reg i) (d.witness i)⟩

def Move.on_part (h : d.Move e f p) (a : Routing d.graph e.graph f) (i : I) :
    Routing (d.part i) (e.part (p i)) (d.image e f p i) :=
  (h i).model ((d.lift i).comp a) (d.reg i)

/-- A bridge in the host cannot separate the ends of a thick source link. -/
theorem Move.gap (h : d.Move e f p) (a : Routing d.graph e.graph f)
    (s : p (d.src l) ∉ e.side m) (t : p (d.src (d.rev l)) ∈ e.side m)
    (u : e.thin m) : d.thin l := by
  by_contra k
  have o (b : Bool) : d.graph.Out (f ⁻¹' (e.far m)ᶜ) (d.foot l b) := by
    rw [Out,thick k]
    exact ⟨mt (h.side (d.src l) (d.leg l b).1 m).mp s,
      not_not.mpr ((h.side _ (d.leg (d.rev l) b).1 m).mpr t)⟩
  have same := only_out ((a.width_le _).trans (narrow u)) (o true) (o false)
  exact (by decide : true ≠ false) (foot_inj (congrArg Prod.fst same)).2

theorem Move.from_mid (h : d.Move e f p) (a : Routing d.graph e.graph f)
    {x : d.Mid} (u : e.thin m) (k : f (d.mid x) ∈ e.far m) :
    p (d.src x.val) ∈ e.side m := by
  by_contra bad
  have o (b : Bool) : d.graph.Out (f ⁻¹' (e.far m)ᶜ) (d.foot x.val b) := by
    rw [Out,neck]
    exact ⟨mt (h.side _ (d.leg x.val b).1 m).mp bad,not_not.mpr k⟩
  have same := only_out ((a.width_le _).trans (narrow u)) (o true) (o false)
  exact (by decide : true ≠ false) (foot_inj (congrArg Prod.fst same)).2

theorem Move.direction (h : d.Move e f p) (a : Routing d.graph e.graph f)
    (k : d.Socket e f l m) : p (d.src (d.rev l)) ∈ e.side m := by
  by_cases t : d.thin l
  · exact h.from_mid a (k.kind.mp t) (Socket.pass_bridge
      (x := ⟨l,t⟩) (y := ⟨m,k.kind.mp t⟩) k a)
  obtain ⟨b,g⟩ := k.pass_double a t
  exact (h.side _ (d.leg (d.rev l) b).1 m).mp g

theorem transfer (a : Routing d.graph e.graph f) :
    ∃ p, d.Move e f p ∧
      (∀ i, Nonempty (Routing (d.part i) (e.part (p i)) (d.image e f p i))) ∧
      (∀ l m, d.Socket e f l m → p (d.src (d.rev l)) ∈ e.side m) ∧
      ∀ l m, p (d.src l) ∉ e.side m → p (d.src (d.rev l)) ∈ e.side m →
        e.thin m → d.thin l := by
  obtain ⟨p,h⟩ := move a
  exact ⟨p,h,fun i => ⟨h.on_part a i⟩,fun _ _ => h.direction a,fun _ _ => h.gap a⟩

#print axioms transfer

end Net
end
end SCG.Graph
