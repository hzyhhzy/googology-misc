import ParenReturnUnder
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- A row-one slide leaves every positive row of the pivot intact.
It therefore acts on the entire tree including its root. -/
theorem Slide.whole (s : Slide X Y (p+1) d 1) (hp : p≤q) (hq : q≤X.n) :
    Rebase X Y q (q+d) (move (p+1) d) := by
  refine ⟨s.emb,hq,Nat.le_trans (move_high _ _ _) (Nat.le_refl _),
    by rw [s.len];omega,?_,?_⟩
  · intro i hi _;rw [move_ge (by omega : p+1≤i)];omega
  intro i hi hn r hr
  rcases Nat.eq_or_lt_of_le (by omega : p+1≤i) with h|h
  · subst i;rw [move_self,s.high hr,move_lt (X.lt (Nat.succ_pos _) _)]
  rw [move_ge (Nat.le_of_lt h),s.copy h hn]

theorem Detached.push (w : Detached X u m p) (e : Rebase X Y p q g)
    (same : g u=a) : Detached Y a m q := by
  have b := w.base
  have y := e.length
  refine ⟨same ▸ e.old b,e.target,?_⟩
  intro x r hx hu hr hp
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hx)
  have xp : p+v≤X.n := by omega
  rw [e.row (by omega : 0<v) xp hr] at hp ⊢
  have l : X.p (p+v) r≤p := by
    apply Nat.le_of_not_gt;intro gt
    rw [e.place gt (Nat.le_trans (X.le _ _) xp)] at hp;omega
  rcases w.safe (by omega : p<p+v) xp hr l with h|⟨g0,h⟩
  · exact .inl (by rw [←same];exact e.mono h (Nat.le_trans b w.le))
  rw [g0,same];exact .inr ⟨rfl,h.imp_left (fun t => by rw [←same,←g0,t,e.zero])⟩

variable [R : Rank h]
namespace Piece

theorem powerShape (w : Piece P m t u i j d y z s) (lt : s<m)
    (v : Entrant P Q (P.actualTree m t u d z s) U m t u k α f) :
    U.top=1 ∧ U.root=P.n-1+k+1 := by
  have a := w.actual.start
  have n := w.dn
  have l := w.length
  have hh := w.height
  have x : P.n≤(P.chosen m t u d z s).n := by omega
  have c := v.entry
  rw [w.budTree lt] at c
  have b : P.n-1<((P.chosen m t u d z s).bud P.n 1).n := by rw [bud_n];omega
  have top := bud_ctrl x (by omega : 0<P.n) (Nat.le_refl 1) (by omega : 1≤h)
  have rt := bud_root x (by omega : 0<P.n) (Nat.le_refl 1) (by omega : 1≤h)
  refine ⟨(c.top_eq b).trans top,?_⟩
  rw [←c.root_eq b (by unfold Live;rw [top];omega),rt,c.place (by omega : P.n-1<P.n)
    (by rw [bud_n];omega)];omega

theorem firstCopy (w : Piece P m t u i j d y z s) (lt : s<m)
    (v : Entrant P Q (P.actualTree m t u d z s) U m t u k α f) :
    Rebase (P.chosen m t u d z s) (U.expand 0) (P.n-1) Q.drop.n f := by
  have e := v.entry
  have a := w.kin.qy
  rw [w.budTree lt] at e
  have l := e.length
  rw [bud_n] at l
  let n := (P.chosen m t u d z s).n-(P.n-1)
  have b : P.n-1+n=(P.chosen m t u d z s).n := by unfold n;omega
  have c := e.cut (v:=n) (by rw [bud_n];omega)
  rw [b,(bud_pre _ _ _).take_eq,show P.n-1+k+n=U.n-1 by omega] at c
  rw [expand_zero,v.dropLen];exact c

def forestBase (Q U : Table h) : Nat → Table h
  | 0 => Q.drop
  | n+1 => U.expand n

theorem copies (w : Piece P m t u i j d y z s) (lt : s<m)
    (v : Entrant P Q (P.actualTree m t u d z s) U m t u k α f) (n : Nat) :
    ∃ g, Rebase (P.chosen m t u d z s) (U.expand n) (P.n-1) (forestBase Q U n).n g ∧
      (∀ x, x≤u → g x=f x) := by
  have l := v.trunk.live
  have u0 := v.before
  have p := v.trunk.start
  induction n with
  | zero => exact ⟨f,w.firstCopy lt v,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,e,hg⟩ := ih
    have sh := l.shiftTerm v.mu n
    have c := w.powerShape lt v
    rw [c.1,c.2] at sh
    have left : P.n-1+k≤(forestBase Q U n).n := by
      cases n with
      | zero => rw [forestBase,v.dropLen];omega
      | succ n => rw [forestBase,l.expand_n];omega
    have eq : (forestBase Q U n).n+U.w=(forestBase Q U (n+1)).n := by
      have r := l.root_w
      rw [c.2] at r
      cases n with
      | zero => rw [forestBase,forestBase,v.dropLen,l.expand_n];omega
      | succ n => rw [forestBase,forestBase,l.expand_n,l.expand_n,Nat.succ_mul];omega
    rw [←eq]
    refine ⟨_,e.comp (sh.whole left e.target),?_⟩
    intro x hx;rw [Function.comp_apply,hg x hx,move_lt (Nat.lt_succ_of_le
      (Nat.le_trans (v.chart.weak hx (Nat.le_of_lt w.length)) u0))]
end Piece
end BM.Table
