import ParenRestore
/-!
Restore a larger prefix, leaving every column in the continuation
unchanged except for the necessary address translation.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {U V : Table h} {p q : Nat} {f g : Nat → Nat} [R : Rank h]

theorem Detached.supply (w : Detached V a h p) (mv : V.Marked)
    (b : Rebase X (V.take p) t a f) (up : Emb Y Q g)
    (bg : Emb (V.take a) Q id)
    (same : ∀ i, i ≤ t → f i = g i)
    (sep : t < Y.n → a < g (t+1)) (ty : t ≤ Y.n)
    (old : X.take t = Y.take t) (my : Y.Marked) (desc : Desc Y X) :
    ∃ U q F, Slot V U a h p q ∧ V ≼ʳ U ∧ Emb (U.take q) Q F ∧ ∀ i, i ≤ a → F i = i := by
  have ht := w.base
  have hp := w.le
  have init := b.background
  rw [take_take,Nat.min_eq_right ht,old] at init
  have ha : (V.take a).n = a := Nat.min_eq_left (by omega)
  have j := init.join ty
  rw [ha] at j
  let T := (V.take a).join Y t f
  have eq : T.take a = V.take a := by
    have s := (V.take a).join_take Y t f
    rwa [ha] at s
  have mt : T.Marked := j.marked my (by rw [eq];exact mv.take _)
  have d := w.slot (Q := T) j.target (fun _ _ e => common_initial eq e.le _)
  have pre := (V.stitch_pre T p).take_eq
  have mm := d.flip.marked mv (by rw [pre];exact mt)
  refine ⟨_,_,combo t a id g,d,?_,?_,fun _ hi => combo_old hi⟩
  · apply d.transport mv mm b (g := retarget t a f) _ old
      (fun _ hi => (retarget_old hi _ _).symm) my desc
    rw [pre];exact j
  rw [pre]
  exact j.combine (by rw [eq];exact bg) up
    (fun i hi => (retarget_old hi _ _).trans (same i hi)) sep

theorem Mask.reserve (m : Mask P Q s f) (hs : s < P.top)
    (mp : P.Marked) (mq : Q.Marked) (mv : V.Marked)
    (d : Detached V Q.n h p)
    (reb : Rebase X (V.take p) P.n Q.n f) (old : X.take P.n = P.lower)
    (e : Mask P.lower (V.take Q.n) s f) (same : SameLow (V.take Q.n) Q s)
    (hk : 0 < k) (desc : Desc (P.expand k) X) :
    ∃ U q F, Slot V U Q.n h p q ∧ V ≼ʳ U ∧ Emb (U.take q) (Q.expand k) F ∧
      ∀ i, i ≤ Q.n → F i = i := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hl := m.live l m.last
  obtain ⟨F,up,ex⟩ := m.terms hs mq k
  apply d.supply mv reb up ((m.recover hs mq e same).extend (hl.lower_pre hk))
    (fun i hi => (ex i hi).symm) _
    (by have := (l.lower_pre hk).le;rw [l.lower_n] at this;exact this)
    (old.trans (l.take_term hk).symm) (mp.expand _) desc
  intro hi
  rw [←m.last,←ex _ (Nat.le_refl _)]
  exact up.mono (Nat.lt_succ_self _) hi

theorem Drive.restore (w : Drive X P) (hj : 0 < j)
    (b : Slide (P.expand j) V P.n (X.n-P.n) P.top)
    (prev : V.take X.n = X.lower) (mv : V.Marked) : V ≺ʳ P := by
  have hn := w.left
  have hq := b.le
  have hv := b.len
  have mx := w.active.npos
  have edge : ∀ r, 0 < r → r < P.top → V.p (X.n-1+1) r = P.n := by
    intro r hr lt
    rw [Nat.sub_add_cancel mx,←V.take_p (Nat.le_refl _),prev,w.active.lower_last,
      seam,w.top,if_pos lt,w.terminal hr lt]
  have wall : Wall V P.n (X.n-1) := by
    refine ⟨by omega,by omega,?_⟩
    intro i hi hi' low
    by_cases he : i=X.n
    · rw [he,←V.take_p (Nat.le_refl _),prev,w.active.lower_last,seam,w.top]
      split
      · rename_i h;rw [w.terminal (by omega : 0 < 1) h];exact Nat.le_refl _
      rw [w.root]
      exact Nat.le_trans (X.le _ _) (Nat.le_of_lt w.pos.lt)
    let y := i-(X.n-P.n)
    have hy : P.n < y := by unfold y;omega
    have hy' : y ≤ (P.expand j).n := by unfold y;omega
    rw [show i=y+(X.n-P.n) by unfold y;omega,b.copy hy hy'] at low ⊢
    rcases Nat.lt_or_ge ((P.expand j).p y 1) P.n with h|h
    · rw [move_lt h];omega
    rw [move_ge h] at low;omega
  have drop : V.take (X.n-1)=X.drop := by
    rw [←w.active.lower_drop,←prev,drop,take_n,Nat.min_eq_left (by omega : X.n ≤ V.n),
      take_take,Nat.min_eq_right (Nat.sub_le _ _)]
  have eq : V.take P.n = X.take P.n := by
    have h := congrArg (fun Z : Table _ => Z.take P.n) drop
    change (V.take _).take _ = X.drop.take P.n at h
    rw [take_take,Nat.min_eq_right (by omega : P.n ≤ X.n-1)] at h
    rw [h]
    exact take_drop hn
  obtain ⟨D,E,k,f,md,hk,top,desc,old,mask,reb,e⟩ := w.data
  have ht : P.top-1 < D.top := by rw [top];have : 0 < P.top := w.pos;omega
  rw [←drop] at reb
  obtain ⟨U,q,F,slot,low,up,same⟩ :=
    mask.reserve ht md w.mp mv (wall.detach mv) reb old (by rw [eq];exact e)
      (by rw [eq];exact w.same) hk desc
  have len : (P.expand k).n+1=P.n+k*P.w := by rw [w.pos.expand_n];have := w.pos.npos;omega
  have hit := b.extend_slot (w.pos.later w.mp hj k) slot (by omega) len edge
    (f := F) (by rw [(P.expand_pre (by omega : k ≤ k+j)).take_eq];exact up) same
  exact (low.trans (hit.rank (w.mp.expand _))).thenBelow (expand_below w.pos.npos _)

end BM.Table
