import SCGGraph

/-! Replacing a vertex by a three-leaf star reflects subcubic topological
containment. Leaves on vacant slots are retained, including at isolated vertices. -/
namespace SCG.Graph
abbrev Star (V : Type) := V × Option Slot

variable {V W : Type} (G : Graph V) {H : Graph W}

def hub (v : V) : Star V := (v,none)
def tip (p : Dart V) : Star V := (p.1,some p.2)
def arm (p : Dart V) : Dart (Star V) := (hub p.1,p.2)
def back (p : Dart V) : Dart (Star V) := (tip p,0)
def link (p : Dart V) : Dart (Star V) := (tip p,1)

theorem tip_inj : Function.Injective (tip (V := V)) := by
  rintro ⟨v,i⟩ ⟨w,j⟩
  simp [tip]

def starMate : Dart (Star V) → Dart (Star V)
  | ((v,none),i) => back (v,i)
  | ((v,some i),k) =>
    if k = 0 then arm (v,i) else
    if k = 1 then link (G.mate (v,i)) else ((v,some i),k)

theorem slots : ∀ k : Slot, k = 0 ∨ k = 1 ∨ k = 2 := by decide

def star : Graph (Star V) where
  mate := G.starMate
  flip := by
    rintro ⟨⟨v,_ | i⟩,k⟩
    · rfl
    rcases slots k with rfl | rfl | rfl
    · rfl
    · change G.starMate (link (G.mate (v,i))) = link (v,i)
      have aux (p : Dart V) : G.starMate (link p) = link (G.mate p) := rfl
      rw [aux,flip_flip]
    · rfl

@[simp] theorem flip_arm (p : Dart V) : G.star.mate (arm p) = back p := rfl
@[simp] theorem flip_back (p : Dart V) : G.star.mate (back p) = arm p := rfl
@[simp] theorem flip_link (p : Dart V) : G.star.mate (link p) = link (G.mate p) := rfl
@[simp] theorem used_arm (p : Dart V) : G.star.Used (arm p) := by
  simp [Used,back,arm,hub,tip,star,starMate]
@[simp] theorem used_back (p : Dart V) : G.star.Used (back p) := by
  rw [← G.flip_arm p,used_mate]; exact G.used_arm _
@[simp] theorem used_link (p : Dart V) : G.star.Used (link p) ↔ G.Used p := by
  simp [Used,link,star,tip,starMate,Prod.ext_iff]
@[simp] theorem unused_tip (p : Dart V) : ¬ G.star.Used (tip p,2) := fun h => h rfl

theorem cubic_hub (v : V) : G.star.CubicAt (hub v) := fun i => G.used_arm (v,i)

theorem hub_of_cubic (x : Star V) (hx : G.star.CubicAt x) : hub x.1 = x := by
  rcases x with ⟨v,_ | i⟩
  · rfl
  · exact (G.unused_tip (v,i) (hx 2)).elim

theorem simple_star : G.star.Simple := by
  constructor
  · rintro ⟨⟨v,_ | i⟩,k⟩ h
    · simp [star,starMate,back,tip]
    rcases slots k with rfl | rfl | rfl
    · simp [star,starMate,arm,hub]
    · exact fun e => (G.used_link (v,i)).mp h (tip_inj e)
    · exact (h rfl).elim
  · rintro ⟨v,_ | i⟩ j k hj hk e
    · exact congrArg Prod.snd (tip_inj (a₁ := (v,j)) (a₂ := (v,k)) e)
    rcases slots j with rfl|rfl|rfl <;> rcases slots k with rfl|rfl|rfl
    all_goals first | rfl | exact (hj rfl).elim | exact (hk rfl).elim
                         | simp [star,starMate,arm,hub,link,tip] at e

def project : Dart (Star V) → Dart V
  | ((v,none),i) => (v,i)
  | ((v,some i),k) => if k = 0 then G.mate (v,i) else (v,i)

def lift : Routing G G.star hub where
  inj := fun _ _ h => congrArg Prod.fst h
  arc q p := G.project q = p ∧ G.star.Used q ∧ G.Used p
  used := fun h => h.2
  unique := fun h k => h.1.symm.trans k.1
  distinct := by
    rintro ⟨v,_ | i⟩ k j p ⟨rfl,hk,hp⟩ ⟨e,hj,_⟩
    · exact congrArg Prod.snd e.symm
    rcases slots k with rfl | rfl | rfl <;> rcases slots j with rfl | rfl | rfl
    all_goals try first | rfl | exact (hj rfl).elim | exact (hk rfl).elim
    · exact ((G.used_link (v,i)).mp hj e.symm).elim
    · exact ((G.used_link (v,i)).mp hk e).elim
  reverse := by
    rintro ⟨⟨v,_ | i⟩,k⟩ p ⟨rfl,h,u⟩
    all_goals refine ⟨?_,(used_mate ..).mpr h,(used_mate ..).mpr u⟩
    · rfl
    rcases slots k with rfl | rfl | rfl
    · exact (G.flip _).symm
    · rfl
    · exact (h rfl).elim
  branch := by
    rintro v ⟨w,i⟩
    constructor
    · rintro ⟨j,e,h,u⟩
      exact ⟨congrArg Prod.fst e.symm,u⟩
    · rintro ⟨e,u⟩
      change w = v at e
      subst w
      exact ⟨i,rfl,G.used_arm (v,i),u⟩
  turn := by
    rintro ⟨v,_ | i⟩ k p h ⟨rfl,hk,hp⟩
    · exact (h ⟨v,rfl⟩).elim
    rcases slots k with rfl | rfl | rfl
    · exact ⟨1,(G.flip _).symm,(G.used_link _).mpr ((G.used_mate _).mp hp),
              (G.used_mate _).mpr hp⟩
    · exact ⟨0,rfl,G.used_back (v,i),(G.used_mate _).mpr hp⟩
    · exact (hk rfl).elim

variable {G} {f : V → W}

theorem Routing.tip_out (b : Routing G H.star (hub ∘ f)) {q : Dart W} {p : Dart V}
    (a : b.arc (back q) p) : b.arc (link q) (G.mate p) := by
  have aux : tip q ∉ Set.range (hub ∘ f) := by simp [hub,tip]
  obtain ⟨j,hj⟩ := b.turn aux a
  rcases slots j with rfl|rfl|rfl
  · exact ((b.used a).2 (b.unique hj a)).elim
  · exact hj
  · exact (H.unused_tip q (b.used hj).1).elim

theorem Routing.tip_in (b : Routing G H.star (hub ∘ f)) {q : Dart W} {p : Dart V}
    (a : b.arc (link q) p) : b.arc (back q) (G.mate p) := by
  have aux : tip q ∉ Set.range (hub ∘ f) := by simp [hub,tip]
  obtain ⟨j,hj⟩ := b.turn aux a
  rcases slots j with rfl|rfl|rfl
  · exact hj
  · exact ((b.used a).2 (b.unique hj a)).elim
  · exact (H.unused_tip q (b.used hj).1).elim

def Routing.compress (b : Routing G H.star (hub ∘ f)) : Routing G H f where
  inj := fun _ _ e => b.inj (congrArg hub e)
  arc q p := b.arc (arm q) p
  used := by
    intro q p h
    exact ⟨(H.used_link q).mp (b.used (b.tip_out (b.reverse h))).1,(b.used h).2⟩
  unique := fun h k => b.unique h k
  distinct := fun h k => b.distinct h k
  reverse := by
    intro q p h
    have hh := b.reverse (b.tip_in (b.reverse (b.tip_out (b.reverse h))))
    simpa only [flip_link,flip_back,flip_flip] using hh
  branch := b.branch
  turn := by
    intro w i p hw h
    apply b.turn _ h
    rintro ⟨v,e⟩
    exact hw ⟨v,congrArg Prod.fst e⟩

theorem star_reflects (h : G.star.Top H.star) : G.Top H := by
  obtain ⟨g,⟨a⟩⟩ := h
  let f : V → W := fun v => (g (hub v)).1
  have eq : g ∘ hub = hub ∘ f := by
    funext v
    exact (H.hub_of_cubic _ (a.cubic _ (G.cubic_hub v))).symm
  have b := G.lift.comp a
  rw [eq] at b
  exact ⟨f,⟨b.compress⟩⟩

#print axioms star_reflects

end SCG.Graph
