import BMCycleSlide
/-! In the outer-cut case, the current long prefix leaves a fresh copy
of the short table over the background of the next turn. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace Cycle

theorem changes (w : Cycle X P G d) (root : X.root = P.root) :
    X.w = P.w + d*G.w := by
  have := w.active.root_w
  have := w.pos.root_w
  have := w.len
  omega

theorem hybrid (w : Cycle X P G d) (hu : P.root ≤ G.root) (root : X.root = P.root)
    (next : Slide P V P.root X.w P.top)
    (eq : V.take (G.root+X.w) = X.turn.take (G.root+X.w)) :
    Slide P.turn V G.root (d*G.w) G.top ∧
      V.take (G.root+d*G.w) = (G.pump d).take (G.root+d*G.w) := by
  have len := w.len
  have width := w.changes root
  have hn := w.pos.root_w
  have h1 := w.left
  have ret : ∀ i, i ≤ X.n → ∀ r, V.p i r = X.turn.p i r :=
    fun _ hi => common_initial eq (by omega)
  have old : ∀ i, i < X.n → ∀ r, V.p i r = X.p i r :=
    fun _ hi r => (ret _ (Nat.le_of_lt hi) r).trans (turn_old hi r)
  have bg : V.take (G.root+d*G.w) = X.take (G.root+d*G.w) :=
    take_same _ (by rw [next.len];omega) (Nat.le_of_lt w.long)
      fun _ hi => old _ (Nat.lt_of_le_of_lt hi w.long)
  refine ⟨⟨w.live.pos,by rw [turn_n];omega,by rw [turn_n,next.len];omega,?_,?_,?_,?_⟩,
    bg.trans w.leading⟩
  · intro i r h
    rw [old _ (by omega : i < X.n),w.old (by omega : i < P.n),turn_old (by omega : i < P.n)]
  · intro r hr;rw [old _ w.long,w.high hr,turn_old h1]
  · intro r hr
    exact (w.returns hr).same fun _ _ hi => old _ (Nat.lt_of_le_of_lt hi w.long) _
  intro i hi hv r
  rw [turn_n] at hv
  rcases Nat.lt_trichotomy i P.n with lt|e|gt
  · rw [old _ (by omega : i+d*G.w < X.n),w.copy hi lt,turn_old lt]
  · subst i
    rw [←len,ret _ (Nat.le_refl _),w.active.turn_seam,w.pos.turn_seam,seam,seam,w.top]
    by_cases e : r < P.top
    · rw [if_pos e,if_pos e,w.low e]
    rw [if_neg e,if_neg e,root,w.old w.pos.lt,move_lt (Nat.lt_of_lt_of_le (P.lt w.pos.pos _) hu)]
  let j := i-P.w
  have hj : P.root < j := by unfold j;omega
  have hj' : j ≤ P.n := by unfold j;omega
  rw [show i+d*G.w=j+X.w by unfold j;omega,show i=j+P.w by unfold j;omega,
    next.copy hj hj',w.pos.turn_copy hj hj',width,move_cross hu (by omega : G.root ≤ P.root+P.w)]

theorem outer (w : Cycle X P G d) (hu : P.root ≤ G.root)
    (hs : P.root = G.root → P.top < G.top) (root : X.root = P.root) :
    ∃ V A, Cycle X.turn V A d ∧ Slide P.turn V G.root (d*G.w) G.top ∧
      V.take (G.root+d*G.w) = (G.pump d).take (G.root+d*G.w) := by
  have p := w.active.slide w.mx
  rw [root,w.top] at p
  have h1 := w.left
  have h2 := w.long
  have bg := take_same (P := P) (Q := X) G.root (Nat.le_of_lt h1) (by omega)
    fun _ hi r => (w.old (Nat.lt_of_le_of_lt hi h1) r).symm
  obtain ⟨V,next,eq⟩ := p.lift hu (by omega) (Nat.le_of_lt h1) bg
  have mt := w.mx.turn w.active
  have mv := next.shared_mark p hu eq (by omega) w.mp mt
  have safe : Safe G.root G.top P.top P.root := by
    unfold Safe;by_cases e : P.root = G.root
    · exact .inr ⟨e,.inr (Nat.le_of_lt (hs e))⟩
    exact .inl (by omega)
  obtain ⟨A,c,_⟩ := w.slide p next safe eq.symm mt mv
  exact ⟨V,A,c,w.hybrid hu root next eq⟩

end Cycle
end BM.Table
