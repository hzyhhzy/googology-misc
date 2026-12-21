import ParenDrive
/-!
One further outer turn, carrying the stored descent along.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {V : Table h}

namespace Drive
theorem last_high (w : Drive X P) (hr : P.top ≤ r) :
    X.lower.p X.n r = P.lower.p P.n r := by
  rw [w.active.lower_last,w.pos.lower_last,seam,seam,w.top,w.root,w.upper hr,
    w.old (Nat.le_of_lt w.pos.lt) (by have := w.pos.lt;omega)]


theorem width (w : Drive X P) : X.w = P.w+(X.n-P.n) := by
  have h := w.active.root_w
  have := w.pos.root_w
  have := w.left
  rw [w.root] at h;omega

theorem hybrid (w : Drive X P) (next : Slide P V P.root X.w P.top)
    (eq : V.take (P.n-1+X.w) = X.turn.take (P.n-1+X.w)) :
    Slide P.turn V P.n ((X.n-P.n)) P.top ∧ V.take X.n = X.lower := by
  have width := w.width
  have hn := w.pos.root_w
  have he := Nat.add_sub_of_le (Nat.le_of_lt w.left)
  have h1 := w.left
  have h2 := w.pos.lt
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
  refine ⟨⟨w.pos.npos,by rw [turn_n];omega,by rw [turn_n,next.len];omega,?_,?_,?_,?_⟩,bg⟩
  · intro i r h
    rw [old _ (by omega : i < X.n),w.old (by omega : i ≤ P.n) (by omega)]
    rcases h with lt | ⟨eq,hr⟩
    · rw [turn_old (by omega : i < P.n)]
    rw [eq,w.pos.turn_seam,seam,if_pos hr]
  · intro r hr
    rw [he,←V.take_p (Nat.le_refl X.n),bg,
      w.last_high hr,w.pos.lower_last,w.pos.turn_seam]
  · intro r hr
    rw [he]
    have c := w.front.low hr
    rw [he] at c
    apply Chain.step
    rw [ret _ (Nat.le_refl _),w.active.turn_seam,seam,w.top,if_pos hr]
    exact (c.next (Nat.ne_of_gt h1)).same fun _ _ hi =>
      old _ (Nat.lt_of_le_of_lt hi (X.lt w.active.npos _)) _
  intro i hi hv r
  rw [turn_n] at hv
  let j := i-P.w
  have hj : P.root < j := by unfold j;omega
  have hj' : j ≤ P.n := by unfold j;omega
  rw [show i+(X.n-P.n)=j+X.w by unfold j;omega,show i=j+P.w by unfold j;omega,
    next.copy hj hj',w.pos.turn_copy hj hj',width,move_cross (by omega : P.root ≤ P.n)
      (by omega : P.n ≤ P.root+P.w)]

theorem outer (w : Drive X P) :
    ∃ V, Drive X.turn V ∧ Slide P.turn V P.n ((X.n-P.n)) P.top ∧
      V.take X.n = X.lower := by
  have p := w.active.slide w.mx
  rw [w.root,w.top] at p
  have h1 := w.left
  have ht := w.pos.lt
  have bg := take_same (P := P) (Q := X) (P.n-1) (by omega) (by omega)
    fun i hi r => (w.old (by omega : i ≤ P.n) (by omega) (r := r)).symm
  obtain ⟨V,next,eq⟩ := p.lift (by omega : P.root ≤ P.n-1)
    (by omega) (by omega) bg
  have mt := w.mx.turn w.active
  have mv := next.shared_mark p (by omega) eq (by omega) w.mp mt
  have same : ∀ ⦃i r⦄, Safe (P.n+X.w) (P.top-1) r i → X.turn.p i r = V.p i r := by
    intro i r hs
    rcases hs with lt | ⟨e,h⟩
    · exact (common_initial eq (by omega : i ≤ P.n-1+X.w) _).symm
    have low : r < P.top := by have : 0 < P.top := w.pos;omega
    rw [e,next.copy ht (Nat.le_refl _),p.copy ht (by omega),w.old (Nat.le_refl _) (fun _ => low)]
  obtain ⟨c,_⟩ := w.slide p next (.inl (by omega)) same mt mv
  exact ⟨V,c,w.hybrid next eq⟩

end Drive
end BM.Table
