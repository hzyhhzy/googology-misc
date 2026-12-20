import BMStageCycle
/-! Simultaneous change of background for closed bodies. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Slot.slid_common (w : Slot U V (a+d) s p q) (lp : Slide P U u d m)
    (lq : Slide Q V u d m) (safe : Safe a s m u)
    (bg : P.take a = Q.take a) (ha : a ≤ P.n) (hb : a ≤ Q.n) :
    U.take (a+d) = V.take (a+d) := by
  apply take_same _ (Nat.le_trans w.left w.le) (Nat.le_trans w.right w.ge)
  intro i hi r
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    by_cases low : r ≤ s
    · exact w.fixed (.of_le (Nat.le_refl _) low)
    have hr : a = u → m ≤ r := by
      intro e
      exact Nat.le_trans (safe.limit lp.pos e.symm) (by omega)
    rw [lp.row safe.le ha hr,lq.row safe.le hb hr,common_initial bg (Nat.le_refl _)]
  exact w.fixed (.inl lt)

theorem Slide.past (lp : Slide P U u d m) (lq : Slide Q V u d m) (hu : u ≤ a)
    (bg : U.take (a+d) = V.take (a+d))
    (small : P.n ≤ Q.n) (prior : ∀ i, i < P.n → ∀ r, P.p i r = Q.p i r)
    (hi : i < U.n) (r : Nat) : U.p i r = V.p i r := by
  by_cases e : i ≤ a+d
  · exact common_initial bg e _
  have := lp.len
  rw [show i=i-d+d by omega,lp.copy (by omega : u < i-d) (by omega),
    lq.copy (by omega : u < i-d) (by omega),prior _ (by omega)]

theorem Slide.shared_mark (lp : Slide P U u d m) (lq : Slide Q V u d m) (hu : u ≤ a)
    (bg : U.take (a+d) = V.take (a+d)) (ha : a ≤ Q.n)
    (mp : P.Marked) (mv : V.Marked) : U.Marked := by
  apply lp.marked mp
  intro i hi r
  have h : i ≤ a+d := by omega
  rw [common_initial bg h,common_initial bg h]
  exact (mv i (by rw [lq.len];omega) _).same
    (fun _ _ ht => common_initial bg (Nat.le_trans ht (Nat.le_trans (V.le _ _) h)) _)

theorem Cycle.slide (w : Cycle X P G d) (lx : Slide X U u k m)
    (lp : Slide P V u k m) (safe : Safe G.root G.top m u)
    (same : U.take (G.root+k) = V.take (G.root+k)) (mu : U.Marked) (mv : V.Marked) :
    ∃ A, Cycle U V A d ∧ A.root = G.root+k ∧ A.top = G.top := by
  have hu := safe.le
  have gr := w.live.lt
  have hu' : u < G.n := Nat.lt_of_le_of_lt hu w.live.lt
  have hm : u = G.root → m ≤ G.top := safe.limit lx.pos
  have h1 := w.left
  have h2 := w.right
  have h3 := w.len
  have hi : u < X.n := by omega
  have hi' : u < P.n := by omega
  obtain ⟨A,g,old⟩ := lx.lift hu (by omega) (Nat.le_of_lt w.live.lt) w.common.symm
  have ma := g.shared_mark lx hu old (by omega) w.mg mu
  have ea := g.root w.live hu'
  rw [move_ge hu] at ea
  have ta := g.top hu'
  have wa := g.width w.live hu
  have sameA := same.symm.trans old.symm
  refine ⟨A,⟨mu,mv,ma,g.live w.live hu',lp.live w.pos hi',
    by rw [ea,lp.len];omega,by rw [lp.len,g.len];omega,
    by rw [lx.len,lp.len,wa];omega,fun _ h => lp.past g hu sameA h2 (fun _ ht => w.prior ht) h,?_,
    by rw [lx.top hi,lp.top hi',w.top],?_,?_,?_⟩,ea,ta⟩
  · intro i eh r
    apply lx.past (g.pump w.live hu hm d) hu _ (by rw [w.live.pump_n];omega)
      (fun _ h => w.prev h) eh
    rw [take_same (P := A.pump d) (Q := A) (G.root+k)
      (by rw [(g.live w.live hu').pump_n,g.len];omega)
      (by rw [g.len];omega) (fun i hj => pump_old (by rw [g.len];omega : i < A.n) d)]
    exact old.symm
  · intro r hr
    rw [lp.top hi'] at hr
    rw [lx.len,lp.len,lx.copy hi (Nat.le_refl _),lp.copy hi' (Nat.le_refl _),w.low hr,
      move_conjugate hu,ea,wa]
  · rw [lx.root w.active hi,lp.root w.pos hi',lp.top hi',ea,ta,wa]
    rcases w.modes with ⟨le,h,ex⟩|⟨le,h,ex⟩
    · left
      rw [ex,move_ge (by omega : u ≤ P.root+d*G.w),move_ge (by omega : u ≤ P.root)]
      exact ⟨by omega,fun eq => h (by omega),by omega⟩
    right
    rw [ex]
    have z : move u k P.root ≤ G.root+k := by have := move_high u k P.root;omega
    exact ⟨z,fun eq => h (by have := move_high u k P.root;omega),rfl⟩
  rcases w.supply with eq|⟨t,ht,f⟩
  · left
    subst P
    exact lp.rebase.unique g.rebase (same_pre sameA (by omega)) (fun _ _ => rfl)
  exact .inr ⟨t+k,by rw [ea];omega,f.slide lp g (by omega)⟩

end BM.Table
