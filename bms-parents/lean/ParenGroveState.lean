import ParenGroveEnd
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

theorem Layout.bud (w : Layout Q l g H) (qn : q≤Q.n)
    (eq : q=l+1) (aux : Auxiliary Q q) : Layout Q q (setBlock g q q) H := by
  have t : Bed Q q q := .single (by omega) qn (.free (fun _ _ a b e => aux.unused a b (by omega)))
  refine ⟨?_,?_,?_⟩
  · intro j hj jq
    rcases Nat.eq_or_lt_of_le jq with e|e
    · subst j
      exact ⟨q,q,Nat.le_refl _,Nat.le_refl _,t,fun _ a _ => if_neg (by omega)⟩
    exact (w.house hj (by omega)).map (w.closed hj (by omega : j≤l))
      (fun _ _ h => if_pos (by omega))
  · intro i h n;rw [setBlock];split
    · have := w.closed h (by omega : i≤l);omega
    exact Nat.le_refl _
  intro i j hi ij jq h same
  rcases Nat.eq_or_lt_of_le jq with e|e
  · rw [e];exact aux
  rw [setBlock,if_pos (by omega : i<q)] at h
  exact w.aux hi ij (by omega) h same

def grovePlace (b k i : Nat) := if i≤b then i else k+(i-b)

theorem PrefixPlaces.grove (bk : b≤k) (bq : b≤q) (bound : k+(q-b)≤x) :
    PrefixPlaces x q (grovePlace b k) := by
  constructor
  · intro i hi n;rw [grovePlace];split <;> omega
  intro i j hi ij n
  rw [grovePlace,grovePlace];split <;> split <;> omega

theorem SkipPatch.groveState (w : SkipPatch P Q x b m u x q f)
    (old : MarkedState P f c' N) (v : Grove P Q x b m u q l)
    (bk : b<k+1) (kx : k+1<x) (reach : Chain P 1 x (k+1)) (bound : k+(q-b)≤x) :
    InBounds Q N := by
  have a := v.bound
  have b0 := w.bn
  have n := w.le
  have h := w.hinge.ge
  have g := w.front (v.extra w.ux h) old
  have fence := w.hinge.wallAt (Nat.le_refl _) w.cut
  have place := PrefixPlaces.grove (by omega : b≤k) (by omega : b≤q) bound
  have first := w.soon b0 bk w.le w.free reach
  have strict := old.palette.apart b0 bk (by omega) first (fun z => z.leaf kx w.le reach)
  let H := c' ∘ grovePlace b k
  have e : Layout Q l (setBlock (setBlock f b b) (b+1) l) H := by
    apply g.widen (v.bed w.mq fence)
    · intro j _ c;dsimp only [H,Function.comp_apply,grovePlace];rw [if_pos (by omega)]
    intro j t h jb bt tl
    dsimp only [H,Function.comp_apply,grovePlace]
    rw [if_neg (by omega : ¬t≤b)]
    exact Nat.lt_of_le_of_lt (old.palette.mono h (by omega) w.crown.le)
      (Nat.lt_of_lt_of_le strict (old.palette.mono (by omega) (by omega) (by omega)))
  have endAt : ∃ g', Layout Q q g' H := by
    by_cases eq : q=l
    · rw [eq];exact ⟨_,e⟩
    exact ⟨_,e.bud h (by omega) (v.bud w.mq fence (by omega))⟩
  obtain ⟨g',t'⟩ := endAt
  exact w.hinge.parallel.reuse old w.mq (w.cleared old.tended) t' place (fun _ _ _ => rfl)

end BM.Table
