import BMWitness
namespace BM
set_option autoImplicit false
variable {a u d i x : Nat}

theorem move_bypass (hu : u ≤ a) (hi : a ≤ u+d) (x : Nat) :
    move a 1 (move u d x) = move u (d+1) x := by
  unfold move
  repeat' first | split | omega

namespace Table
variable {h j k l b p q v y t r s m : Nat} {P Q U V : Table h}

theorem Slide.lift (w : Slide P U u d m) (hp : u ≤ a) (ha : a ≤ P.n)
    (hb : a ≤ Q.n) (bg : Q.take a = P.take a) :
    ∃ V, Slide Q V u d m ∧ V.take (a+d) = U.take (a+d) := by
  have he := same_pre bg hp
  have b := w.rebase.background
  rw [←he] at b
  have len := w.len
  have hlen : (U.take (u+d)).n = u+d := Nat.min_eq_left (by omega)
  have joined := b.join (Nat.le_trans hp hb)
  rw [hlen] at joined
  have alias : ∀ i, i ≤ u → retarget u (u+d) (move u d) i = move u d i :=
    fun _ hi => retarget_old hi _ _
  have j := joined.alias alias (by intro i hi _;rw [move_ge (by omega : u ≤ i)];omega)
  let V := (U.take (u+d)).join Q u (move u d)
  have old : ∀ x, x ≤ u+d → ∀ r, V.p x r = U.p x r := by
    intro x hx r
    unfold V
    rw [←((U.take (u+d)).join_pre Q u (move u d)).eq
      (by rw [hlen];exact hx : x ≤ (U.take (u+d)).n),U.take_p hx]
  have n : V.n = Q.n+d := by
    change Rebase Q V u (u+d) (move u d) at j
    have := j.length
    omega
  have copy : ∀ {i}, u < i → i ≤ Q.n → ∀ r, V.p (i+d) r = move u d (Q.p i r) := by
    intro i hi hi' r
    by_cases hr : r = 0
    · rw [hr,base,base,move_ge (by omega)]
      omega
    have c := j.exact hi hi' r (by omega)
    rw [move_ge (Nat.le_of_lt hi)] at c
    exact c
  refine ⟨V,⟨w.pos,by omega,n,?_,?_,?_,copy⟩,?_⟩
  · intro i r hr
    rw [old i (by omega),w.old hr,common_initial bg (by omega : i ≤ a)]
  · intro r hr
    rw [old _ (Nat.le_refl _),w.high hr,common_initial bg hp]
  · intro r hr
    exact (w.low hr).same (fun _ _ hv => old _ hv _)
  apply take_same _ (by omega) (by omega)
  intro i hi r
  by_cases e : i ≤ u+d
  · exact old i e r
  let z := i-d
  have hz : u < z := by unfold z;omega
  have hz' : z ≤ a := by unfold z;omega
  rw [show i=z+d by unfold z;omega,copy hz (by omega),w.copy hz (by omega),common_initial bg hz']

theorem Away.roots (w : Away P a t d b) (c : Twin P Q a t) : Q.root = P.root :=
  c.regular w.live w.outside w.limit

theorem Away.width (w : Away P a t d b) (c : Twin P Q a t) : Q.w = P.w+1 := by
  have := w.roots c
  have := c.len
  have := (c.live w.live).root_w
  have := w.live.root_w
  omega

theorem Away.hybrid (w : Away P a t d b) (c : Twin P Q a t) :
    ∃ V, Twin P.turn V (a+P.w) t ∧ Clone V Q.turn a t ∧
      V.take P.n = P.turn.take P.n := by
  have hl := w.live
  have hq := c.live hl
  have root := w.roots c
  have hu := w.outside
  have lim := w.limit
  have cut := hl.root_w
  have len := c.len
  have le := c.lt
  have width := w.width c
  have ps := hl.slide w.mark
  obtain ⟨V,qs,same⟩ := ps.lift hu (Nat.le_of_lt le) (by omega : a ≤ Q.n) c.bg
  have hv := qs.len
  have old : ∀ i, i ≤ P.n → ∀ r, V.p i r = P.turn.p i r :=
    fun _ hi => common_initial same (by omega)
  refine ⟨V,c.raised hl ps qs hu (fun e => Nat.le.step (lim e))
    (fun _ hi => common_initial same hi),?_,same_pre same (by omega)⟩
  refine ⟨c.pos,by omega,by rw [turn_n];omega,?_,?_,?_⟩
  · intro i hi r
    rw [old _ (by omega : i ≤ P.n),turn_old (by omega : i < Q.n),
      turn_old (by omega : i < P.n),c.old hi]
  · intro r hr
    rw [old _ (by omega : a ≤ P.n),turn_old le,
      turn_old (by omega : a+1 < Q.n),c.tip r hr]
  intro i hi hi' r hr
  rcases Nat.lt_trichotomy i P.n with l|e|g
  · rw [old _ (by omega : i ≤ P.n),turn_old l,turn_old (by omega : i+1 < Q.n),c.copy hi l r hr]
  · subst i
    rw [old _ (Nat.le_refl _),←len,hq.turn_seam,hl.turn_seam,seam,seam,c.tops,root]
    by_cases e : r < P.top
    · rw [if_pos e,if_pos e,c.low hr e]
    rw [if_neg e,if_neg e,c.old hu,move_lt (Nat.lt_of_lt_of_le (P.lt hl.pos _) hu)]
  let x := i-P.w
  have hx : P.root < x := by unfold x;omega
  have hx' : x ≤ Q.n := by unfold x;omega
  rw [show i+1=x+Q.w by unfold x;omega,show i=x+P.w by unfold x;omega,
    hq.turn_copy (by omega : Q.root < x) hx',qs.copy hx hx',root,width,
    move_bypass hu (by omega : a ≤ P.root+P.w)]

end Table
end BM
