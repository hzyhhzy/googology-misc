import BMDeck
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

theorem Live.inside (l : G.Live) (o : G.Ordinary) (hi : G.root < i) (hi' : i ≤ G.n) :
    G.root ≤ G.p i 1 := by
  have c := l.root_chain o.marked (show 1 ≤ G.top from l)
  exact o.inside (Nat.le_refl _) (.step c) hi hi'

theorem Live.lower_copy (l : G.Live) (hi : G.root < i)
    (hi' : i ≤ G.n) (d r : Nat) :
    (G.pump d).lower.p (i+d*G.w) r = move G.root (d*G.w) (G.lower.p i r) := by
  rcases Nat.eq_or_lt_of_le hi' with e|e
  · subst i
    have f := l.pump d
    rw [←l.pump_n,f.lower_last,l.lower_last,seam,seam,l.pump_top]
    by_cases hr : r < G.top
    · rw [if_pos hr,if_pos hr,l.pump_n,l.pump_copy l.lt (Nat.le_refl _)]
    rw [if_neg hr,if_neg hr,l.pump_root,l.pump_head _ _ (by omega : G.top ≤ r),
      move_lt (G.lt l.pos _)]
  rw [lower_old (by rw [l.pump_n];omega : i+d*G.w < (G.pump d).n),
    lower_old e,l.pump_copy hi (Nat.le_of_lt e)]

theorem Orbit.inside_column (w : Orbit C G d) (e : G.root+d*G.w < C.n) (r : Nat) :
    C.lower.p C.lower.n r = move G.root (d*G.w) (G.lower.p (C.n-d*G.w) r) := by
  have := w.right
  rw [w.fit.eq (Nat.le_refl _),w.critical.live.lower_n,
    ← w.live.lower_copy (by omega : G.root < C.n-d*G.w) (by omega),
    Nat.sub_add_cancel (by omega : d*G.w ≤ C.n)]

theorem Orbit.inside_first (w : Orbit C G d) (e : G.root+d*G.w < C.n) :
    G.root+d*G.w ≤ C.p C.n 1 := by
  rcases Nat.eq_or_lt_of_le w.right with eq|lt
  · have c := w.live.root_le w.std.marked (show 1 ≤ G.top from w.live)
    rw [w.full eq,w.live.pump_n,w.live.pump_copy w.live.lt (Nat.le_refl _),move_ge c]
    omega
  have z := w.critical.live.lower_first.le
  rw [w.inside_column e,lower_old (by omega : C.n-d*G.w < G.n)] at z
  have c := w.live.inside w.std.ordinary (by omega : G.root < C.n-d*G.w) (by omega)
  rw [move_ge c] at z
  omega

theorem Stage.deck (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    Deck P G.root (G.root+d*G.w) G.top := by
  have hn := w.n
  have ev := w.right
  refine ⟨w.input,w.live.pos,w.lt,by omega,w.live,?_,?_,?_,
    Nat.le_trans (w.inside_first e) (w.steps.first w.active.npos).le⟩
  · intro r hr
    exact (w.live.pump_ret w.std.marked hr d).same (fun _ _ hi => w.prev (by omega) _)
  · intro r hr
    rw [w.prev (by omega : G.root+d*G.w < P.n),w.live.pump_head _ _ hr,w.prior w.live.lt]
  intro i hi hi' r
  rw [Nat.add_sub_cancel_left,w.prev hi',w.prior (by omega : i-d*G.w < G.n),
    ← w.live.pump_copy (by omega : G.root < i-d*G.w) (by omega),Nat.sub_add_cancel (by omega)]

end BM.Table
