import ParenRepeat
/-!
A high incoming edge in a crossed interval supplies a pulse below
the matrix. If the cut is later than its source, use the edge
crossing the cut in one extra copy.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


theorem Live.later_span (hl : P.Live) (mp : P.Marked) (w : Span P d P.n)
    (hcut : d+1 < P.root) (k : Nat) :
    ∃ z, (P.expand k).n < z ∧ Span (P.expand (k+1)) d z := by
  have hlr := hl.lt
  obtain ⟨i,hi,hi',hp,hp'⟩ := w.cross (by omega : d < P.root-1) (by omega)
  have one := hl.root_le mp (show 1 ≤ P.top from hl)
  have il : i < P.n := by
    rcases Nat.eq_or_lt_of_le hi' with e|e
    · rw [e] at hp';omega
    exact e
  have ri : P.root ≤ i := by omega
  have ww := hl.root_w
  have ub := hl.bound_copy il (Nat.le_refl (k+1))
  have big : (P.expand k).n < i+(k+1)*P.w := by rw [hl.expand_n,Nat.succ_mul];omega
  have nn : i ≤ i+(k+1)*P.w := by omega
  by_cases H : 1 < P.top
  · have grow := hl.longer (Nat.succ_pos k)
    have old : Span (P.expand (k+1)) d P.n := by
      refine ⟨w.lt,grow,?_⟩
      intro q hq hq'
      obtain ⟨v,hv,hv',r,s⟩ := w.cross hq hq'
      have f : (P.expand (k+1)).p v 1 = P.p v 1 := by
        rcases Nat.eq_or_lt_of_le hv' with l|l
        · subst v; rw [hl.expand_seam (Nat.succ_pos k),seam,if_pos H]
        exact expand_old l _ _
      exact ⟨v,hv,hv',f.symm ▸ r,f.symm ▸ s⟩
    have ht := hl.bound_copy hl.lt (Nat.le_refl (k+1))
    refine ⟨_,by rw [hl.expand_n,Nat.succ_mul];omega,⟨by rw [Nat.succ_mul];omega,ht,?_⟩⟩
    intro q hq hq'
    by_cases fq : q < P.n
    · obtain ⟨v,hv,hv',lo,hi⟩ := old.cross hq fq
      exact ⟨v,hv,by rw [Nat.succ_mul];omega,lo,hi⟩
    have c := hl.head_path mp H (by omega : 1 ≤ k+1) (Nat.le_refl _)
    rw [Nat.one_mul,hl.root_w] at c
    obtain ⟨j,u,hj,hj',d'⟩ := c.crossed (by omega : P.n < q+1) (by omega)
    have := u.le
    have := d'.le
    exact ⟨j,by omega,by omega,by omega,by omega⟩
  have edge : (P.expand (k+1)).p (i+(k+1)*P.w) 1 = P.p i 1 := by
    rcases Nat.eq_or_lt_of_le ri with eq|eq
    · subst i;exact hl.expand_head (Nat.le_refl _) (by omega)
    rw [hl.expand_copy eq il (Nat.le_refl _),move_lt (by omega : P.p i 1 < P.root)]
  refine ⟨_,big,⟨by omega,ub,?_⟩⟩
  intro q hq hq'
  by_cases c : P.p i 1 ≤ q
  · exact ⟨_,hq',Nat.le_refl _,by rw [edge];omega,by rw [edge];omega⟩
  obtain ⟨j,hj,hj',l,r⟩ := w.cross hq (by omega)
  have jy : j < P.n := by
    rcases Nat.eq_or_lt_of_le hj' with e|e
    · rw [e] at r; omega
    exact e
  exact ⟨j,hj,by rw [Nat.succ_mul];omega,by rw [expand_old jy];omega,by rw [expand_old jy];omega⟩

variable [R : Rank h]

theorem Span.pulse (w : Span P d P.n) (mp : P.Marked) (hl : P.Live)
    (cut : a < P.root) (ha : a ≤ d) (hb : d < b) (hb' : b < P.n)
    (hs : 0 < s) (hh : s ≤ h) (hp : P.p b s = a) (k : Nat) :
    (P.expand k).pulse a s ≺ʳ P := by
  have hn := hl.npos
  have hax : a ≤ (P.expand k).n := by rw [hl.expand_n];omega
  by_cases inc : P.root ≤ b
  · have up := hl.bound_copy hb' (Nat.le_refl (k+1))
    have gt : (P.expand k).n < b+(k+1)*P.w := by
      rw [hl.expand_n,Nat.succ_mul];have := hl.root_w;omega
    have v (r : Nat) (hr : 0 < r) (hrs : r ≤ s) :
        Chain (P.expand (k+1)) r (b+(k+1)*P.w) a := by
      have c := (mp.reaches_row hs (Nat.le_of_lt hb') hp hr hrs).pump_move
        (Nat.le_of_lt hb') mp hl (k+1)
      rw [move_ge inc,move_lt cut] at c
      rw [hl.expand] at up ⊢
      exact c.cut ((P.pump _).take_pre _) up
    exact ((P.expand_pre (Nat.le_succ k)).pulse_emb hax hh gt up v).rank
      (mp.expand _) |>.thenBelow (expand_below hn _)
  obtain ⟨z,hz,hc⟩ := hl.later_span mp w (by omega) k
  have nd : d ≤ (P.expand k).n := by rw [hl.expand_n];omega
  obtain ⟨X,f,e,u⟩ := hc.reserve (mp.expand _) nd hz
  have ex := P.expand_pre (Nat.le_succ k)
  have t : Pre (P.expand k) X := by
    have eq := e.eq.trans ex.take_eq
    have d := X.take_pre (P.expand k).n
    rwa [eq] at d
  have v (r : Nat) (hr : 0 < r) (hrs : r ≤ s) : Chain X r (f b) a := by
    have c := (mp.reaches_row hs (Nat.le_of_lt hb') hp hr hrs).expand_old hb' (k+1)
    have j := e.path (by rw [hl.expand_n];omega : b ≤ (P.expand (k+1)).n) c
    rwa [e.fix a ha] at j
  have ub : b ≤ (P.expand (k+1)).n := by rw [hl.expand_n];omega
  exact (t.pulse_emb hax hh (e.hit_before hb ub) (e.size ub) v).rank e.mp
    |>.thenBelow (u.1.thenBelow (expand_below hn _))

theorem Clone.crossed (e : Clone P Q a t) (mp : P.Marked)
    (hl : P.Live) (cut : a < P.root) (tree : Span P d P.n)
    (ha : a ≤ d) (hb : d < b) (hb' : b < P.n) (hs : t < s) (hh : s ≤ h)
    (hp : P.p b s = a) : Q ≼ʳ P := by
  have hn := tree.lt
  apply Weak.of_terms
  intro k _
  have lt := tree.pulse mp hl cut ha hb hb' (by omega) hh hp k
  have hax : a ≤ (P.expand k).n := by rw [hl.expand_n];omega
  have ml := (mp.expand k).pulse hax hh
  have lp := pulse_live e.pos hax (by omega : 0 < s) hh
  have rt := pulse_root e.pos hax (by omega : 0 < s) hh
  have e' := (e.expand hl cut k).high ((P.expand k).pulse_pre a s) ml lp rt
    (by rw [pulse_top e.pos hax hh];exact hs)
  exact e'.thenBelow lt

end BM.Table
