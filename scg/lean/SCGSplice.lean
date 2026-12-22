import SCGUncross

/-! Splice two loopless cubic graphs by removing one vertex on either side
and pairing the three exposed half-edges slot by slot. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W X : Type} {G : Graph V} {H : Graph W} {K : Graph X} {π : W → X}

namespace Torso

/-- Describe a complete projection by the image of each directed torso edge. -/
structure Expansion (H : Graph W) (K : Graph X) (π : W → X) where
  put : Dart X → Dart W
  inj : Function.Injective put
  start : ∀ p, π (put p).1 = p.1
  flip : ∀ p, H.mate (put p) = put (K.mate p)
  cover : ∀ q, π (H.mate q).1 ≠ π q.1 → ∃ p, put p = q

namespace Expansion

def torso (e : Expansion H K π) (reg : K.Full) : Torso H K π where
  wire q p := e.put p = q
  out := by
    rintro _ p rfl
    exact ⟨e.start p,by simp [e.flip,e.start,reg p]⟩
  used := fun {_ p} _ => reg.used p
  same h k := e.inj (h.trans k.symm)
  unique h k := h.symm.trans k
  cover := by
    intro x q h
    have n : π (H.mate q).1 ≠ π q.1 := fun k => h.2 (k.trans h.1)
    obtain ⟨⟨y,i⟩,rfl⟩ := e.cover q n
    obtain rfl : y = x := (e.start _).symm.trans h.1
    exact ⟨i,rfl⟩
  reverse := by rintro _ p rfl; exact (e.flip _).symm

theorem complete (e : Expansion H K π) (reg : K.Full) : (e.torso reg).Complete :=
  fun _ _ => ⟨_,rfl⟩

end Expansion
end Torso

namespace Splice
abbrev Rest (v : V) := {x : V // x ≠ v}
abbrev Space (v : V) (w : W) := Rest v ⊕ Rest w
variable {v : V} {w : W}

def left (v : V) (w : W) : Space v w → V := Sum.elim Subtype.val (fun _ => v)
def right (v : V) (w : W) : Space v w → W := Sum.elim (fun _ => w) Subtype.val

def drop (g : G.Full) (v : V) (i : Slot) : Dart (Rest v) :=
  (⟨(G.mate (v,i)).1,g _⟩,(G.mate (v,i)).2)

def keep (v : V) (p : Dart V) (h : p.1 ≠ v) : Dart (Rest v) := (⟨_,h⟩,p.2)

def l (w : W) (p : Dart (Rest v)) : Dart (Space v w) := (Sum.inl p.1,p.2)
def r (v : V) (p : Dart (Rest w)) : Dart (Space v w) := (Sum.inr p.1,p.2)

def putL (v : V) (w : W) (h : H.Full) (p : Dart V) : Dart (Space v w) :=
  if e : p.1 = v then r v (drop h w p.2) else l w (keep v p e)

def putR (v : V) (w : W) (g : G.Full) (p : Dart W) : Dart (Space v w) :=
  if e : p.1 = w then l w (drop g v p.2) else r v (keep w p e)

def jump (v : V) (w : W) (g : G.Full) (h : H.Full) : Dart (Space v w) → Dart (Space v w)
  | (.inl x,i) => putL v w h (G.mate (x.val,i))
  | (.inr y,i) => putR v w g (H.mate (y.val,i))

variable (v w) (g : G.Full) (h : H.Full)

@[simp] theorem startL (p : Dart V) : left v w (putL v w h p).1 = p.1 := by
  unfold putL
  split
  · exact (by assumption : p.1 = v).symm
  · rfl

@[simp] theorem startR (p : Dart W) : right v w (putR v w g p).1 = p.1 := by
  unfold putR
  split
  · exact (by assumption : p.1 = w).symm
  · rfl

theorem jumpL (p : Dart V) :
    jump v w g h (putL v w h p) = putL v w h (G.mate p) := by
  rcases p with ⟨x,i⟩
  by_cases e : x = v
  · subst x
    rw [putL,dif_pos rfl]
    change putR v w g (H.mate (H.mate (w,i))) = _
    rw [flip_flip,putR,dif_pos rfl,putL,dif_neg (g _)]
    rfl
  rw [putL,dif_neg e]; rfl

theorem jumpR (p : Dart W) :
    jump v w g h (putR v w g p) = putR v w g (H.mate p) := by
  rcases p with ⟨x,i⟩
  by_cases e : x = w
  · subst x
    rw [putR,dif_pos rfl]
    change putL v w h (G.mate (G.mate (v,i))) = _
    rw [flip_flip,putL,dif_pos rfl,putR,dif_neg (h _)]
    rfl
  rw [putR,dif_neg e]; rfl

theorem cover (q : Dart (Space v w)) :
    (∃ p, putL v w h p = q) ∨ (∃ p, putR v w g p = q) := by
  rcases q with ⟨⟨x,e⟩ | ⟨y,e⟩,i⟩
  · exact Or.inl ⟨(x,i),by rw [putL,dif_neg e]; rfl⟩
  · exact Or.inr ⟨(y,i),by rw [putR,dif_neg e]; rfl⟩

def graph : Graph (Space v w) where
  mate := jump v w g h
  flip := by
    intro q
    rcases cover v w g h q with ⟨p,rfl⟩|⟨p,rfl⟩
    · rw [jumpL,jumpL,flip_flip]
    rw [jumpR,jumpR,flip_flip]

theorem mate_graph : (graph v w g h).mate = jump v w g h := rfl

theorem full : (graph v w g h).Full := by
  intro q e
  rcases cover v w g h q with ⟨p,rfl⟩|⟨p,rfl⟩
  · have l := congrArg (left v w) e
    rw [mate_graph,jumpL,startL,startL] at l
    exact g _ l
  have l := congrArg (right v w) e
  rw [mate_graph,jumpR,startR,startR] at l
  exact h _ l

theorem drop_inj : Function.Injective (drop g v) := by
  intro i j e
  have d : G.mate (v,i) = G.mate (v,j) :=
    congrArg (fun q => (q.1.val,q.2)) e
  exact congrArg Prod.snd (G.flip.injective d)

theorem putL_inj : Function.Injective (putL v w h) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  have l := congrArg (fun q => left v w q.1) e
  simp only [startL] at l
  subst y
  by_cases eq : x = v
  · subst x
    rw [putL,dif_pos rfl,putL,dif_pos rfl] at e
    have d : drop h w i = drop h w j :=
      Prod.ext (Sum.inr.inj (congrArg Prod.fst e)) (by have z := congrArg Prod.snd e; exact z)
    exact Prod.ext rfl (drop_inj w h d)
  rw [putL,dif_neg eq,putL,dif_neg eq] at e
  exact Prod.ext rfl (by have z := congrArg Prod.snd e; exact z)

theorem putR_inj : Function.Injective (putR v w g) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  have l := congrArg (fun q => right v w q.1) e
  simp only [startR] at l
  subst y
  by_cases eq : x = w
  · subst x
    rw [putR,dif_pos rfl,putR,dif_pos rfl] at e
    have d : drop g v i = drop g v j :=
      Prod.ext (Sum.inl.inj (congrArg Prod.fst e)) (by have z := congrArg Prod.snd e; exact z)
    exact Prod.ext rfl (drop_inj v g d)
  rw [putR,dif_neg eq,putR,dif_neg eq] at e
  exact Prod.ext rfl (by have z := congrArg Prod.snd e; exact z)

theorem drop_match {x : Rest v} {i j : Slot} (e : G.mate (x.val,i) = (v,j)) :
    drop g v j = (x,i) := by
  have u : G.mate (v,j) = (x.val,i) := by rw [← e,flip_flip]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst u)) (by have z := congrArg Prod.snd u; exact z)

def expandL : Torso.Expansion (graph v w g h) G (left v w) where
  put := putL v w h
  inj := putL_inj v w h
  start := startL v w h
  flip := jumpL v w g h
  cover := by
    rintro ⟨x|y,i⟩ u
    · exact ⟨(x.val,i),by rw [putL,dif_neg x.property]; rfl⟩
    · by_cases e : (H.mate (y.val,i)).1 = w
      · have r := drop_match w h (x := y) (i := i)
          (j := (H.mate (y.val,i)).2) (Prod.ext e rfl)
        exact ⟨(v,(H.mate (y.val,i)).2),by rw [putL,dif_pos rfl]; exact congrArg _ r⟩
      · change left v w (putR v w g (H.mate (y.val,i))).1 ≠ v at u
        rw [putR,dif_neg e] at u
        exact (u rfl).elim

def expandR : Torso.Expansion (graph v w g h) H (right v w) where
  put := putR v w g
  inj := putR_inj v w g
  start := startR v w g
  flip := jumpR v w g h
  cover := by
    rintro ⟨x|y,i⟩ u
    · by_cases e : (G.mate (x.val,i)).1 = v
      · have d := drop_match v g (x := x) (i := i)
          (j := (G.mate (x.val,i)).2) (Prod.ext e rfl)
        exact ⟨(w,(G.mate (x.val,i)).2),by rw [putR,dif_pos rfl]; exact congrArg _ d⟩
      · change right v w (putL v w h (G.mate (x.val,i))).1 ≠ w at u
        rw [putL,dif_neg e] at u
        exact (u rfl).elim
    · exact ⟨(y.val,i),by rw [putR,dif_neg y.property]; rfl⟩

@[simp] theorem leftL (x : Rest v) : left v w (.inl x) = x.val := rfl
@[simp] theorem leftR (y : Rest w) : left v w (.inr y) = v := rfl
@[simp] theorem rightL (x : Rest v) : right v w (.inl x) = w := rfl
@[simp] theorem rightR (y : Rest w) : right v w (.inr y) = y.val := rfl

theorem sides (z : Space v w) : left v w z = v ↔ right v w z ≠ w := by
  cases z with
  | inl x => simp [x.property]
  | inr y => simp [y.property]

theorem onlyL {a b : Space v w} (ne : left v w a ≠ v)
    (e : left v w b = left v w a) : b = a := by
  cases a with
  | inr => exact (ne rfl).elim
  | inl =>
    cases b with
    | inr => exact (ne e.symm).elim
    | inl => exact congrArg Sum.inl (Subtype.ext e)

theorem onlyR {a b : Space v w} (ne : right v w a ≠ w)
    (e : right v w b = right v w a) : b = a := by
  cases a with
  | inl => exact (ne rfl).elim
  | inr =>
    cases b with
    | inl => exact (ne e.symm).elim
    | inr => exact congrArg Sum.inr (Subtype.ext e)

def other (g : G.Full) (v : V) : Rest v := (drop g v 0).1

include h in
theorem ontoL : Function.Surjective (left v w) := by
  intro x
  by_cases e : x = v
  · exact ⟨Sum.inr (other h w),e.symm⟩
  exact ⟨Sum.inl ⟨_,e⟩,rfl⟩

include g in
theorem ontoR : Function.Surjective (right v w) := by
  intro x
  by_cases e : x = w
  · exact ⟨Sum.inl (other g v),e.symm⟩
  exact ⟨Sum.inr ⟨_,e⟩,rfl⟩

theorem linked [Fintype V] [Fintype W] (lg : G.Linked 3) (lh : H.Linked 3) :
    (graph v w g h).Linked 3 := by
  apply linked_of_sides (((expandL v w g h).torso g).width v)
  · exact ⟨.inr (other h w),rfl⟩
  · exact ⟨.inl (other g v),(other g v).property⟩
  · intro s hs sn
    have d (a) (ha : a ∈ s) : right v w a ≠ w := (sides v w a).mp (hs ha)
    exact ((expandR v w g h).complete h).side lh d (fun a m _ => onlyR v w (d a m)) sn
  · intro s hs sn
    have d (a) (ha : a ∈ s) : left v w a ≠ v := hs ha
    exact ((expandL v w g h).complete g).side lg d (fun a m _ => onlyL v w (d a m)) sn

#print axioms linked

end Splice
end
end SCG.Graph
