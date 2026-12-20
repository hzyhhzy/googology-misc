import BMHeadSlide
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace Head

theorem width (w : Head X P G d) : X.w = P.w+d*G.w := by
  have h := w.active.root_w
  have := w.pos.root_w
  have := w.endX
  have := w.len
  rw [w.root] at h;omega

theorem hybrid (w : Head X P G d) (next : Slide P V P.root X.w P.top)
    (eq : V.take (P.n-1+X.w) = X.turn.take (P.n-1+X.w)) :
    Slide P.turn V G.root (d*G.w) G.top ∧ V.take X.n = X.lower := by
  have len := w.len
  have width := w.width
  have hn := w.pos.root_w
  have he := w.endX
  have h1 := w.left
  have h2 := w.pos.lt
  have h3 := w.high
  have ret : ∀ i, i ≤ X.n → ∀ r, V.p i r = X.turn.p i r :=
    fun _ hi => common_initial eq (by omega)
  have old : ∀ i, i < X.n → ∀ r, V.p i r = X.p i r :=
    fun _ hi r => (ret _ (Nat.le_of_lt hi) r).trans (turn_old hi r)
  have bg : V.take X.n = X.lower := by
    have f : V.take X.n = X.lower.take X.n := by
      apply take_same _ (by rw [next.len];omega) (Nat.le_of_eq w.active.lower_n.symm)
      intro i hi r
      rcases Nat.eq_or_lt_of_le hi with h|lt
      · rw [h,ret _ (Nat.le_refl _),w.active.turn_seam,w.active.lower_last]
      rw [old _ lt,lower_old lt]
    rwa [take_all _ (Nat.le_of_eq w.active.lower_n)] at f
  refine ⟨⟨w.live.pos,by rw [turn_n];omega,by rw [turn_n,next.len];omega,?_,?_,?_,?_⟩,bg⟩
  · intro i r h
    rw [old _ (by omega : i < X.n),w.old (by omega : i ≤ P.n) (by omega)]
    rcases h with lt | ⟨eq,hr⟩
    · rw [turn_old (by omega : i < P.n)]
    rw [eq,←len,w.pos.turn_seam,seam,if_pos (Nat.lt_trans hr h3)]
  · intro r hr
    rw [←he,←V.take_p (Nat.le_refl X.n),bg,
      ←len,w.last_high hr,w.pos.lower_last,w.pos.turn_seam]
  · intro r hr
    rw [←he]
    have c := w.front.low hr
    rw [←he] at c
    apply Chain.step
    rw [ret _ (Nat.le_refl _),w.active.turn_seam,seam,w.top,if_pos (Nat.lt_trans hr h3)]
    exact (c.next (Nat.ne_of_gt h1)).same fun _ _ hi =>
      old _ (Nat.lt_of_le_of_lt hi (X.lt w.active.npos _)) _
  intro i hi hv r
  rw [turn_n] at hv
  let j := i-P.w
  have hj : P.root < j := by unfold j;omega
  have hj' : j ≤ P.n := by unfold j;omega
  rw [show i+d*G.w=j+X.w by unfold j;omega,show i=j+P.w by unfold j;omega,
    next.copy hj hj',w.pos.turn_copy hj hj',width,move_cross (by omega : P.root ≤ G.root)
      (by omega : G.root ≤ P.root+P.w)]

theorem outer (w : Head X P G d) :
    ∃ V A, Head X.turn V A d ∧ Slide P.turn V G.root (d*G.w) G.top ∧
      V.take X.n = X.lower := by
  have p := w.active.slide w.mx
  rw [w.root,w.top] at p
  have h1 := w.left
  have len := w.len
  have ht := w.pos.lt
  have bg := take_same (P := P) (Q := X) (P.n-1) (by omega) (by omega)
    fun i hi r => (w.old (by omega : i ≤ P.n) (by omega) (r := r)).symm
  obtain ⟨V,next,eq⟩ := p.lift (by omega : P.root ≤ P.n-1)
    (by omega) (by omega) bg
  have mt := w.mx.turn w.active
  have mv := next.shared_mark p (by omega) eq (by omega) w.mp mt
  have same : ∀ ⦃i r⦄, Safe (G.root+X.w) G.top r i → X.turn.p i r = V.p i r := by
    intro i r hs
    rcases hs with lt | ⟨e,h⟩
    · exact (common_initial eq (by omega : i ≤ P.n-1+X.w) _).symm
    have low : r ≤ G.top := by have := w.live.pos;omega
    rw [e,←len,next.copy ht (Nat.le_refl _),p.copy ht (by omega),w.old (Nat.le_refl _) (fun _ => low)]
  obtain ⟨A,c,_⟩ := w.slide p next (.inl (by omega)) same mt mv
  exact ⟨V,A,c,w.hybrid next eq⟩

end Head
end BM.Table
