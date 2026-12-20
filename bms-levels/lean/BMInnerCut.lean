import BMDouble
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

theorem Marked.reaches_row (mp : P.Marked) (_hs : 0 < s) (hb : b ≤ P.n)
    (hp : P.p b s = a) (_hr : 0 < r) (hrs : r ≤ s) : Chain P r b a := by
  rw [←hp]
  exact mp.mono hb (.one _ _ _) hrs

theorem pulse_marked_at (mp : P.Marked) (ha : a ≤ P.n) (hs : s ≤ h) :
    (P.cap a s).Marked :=
  (mp.take a).pulse (Nat.le_of_eq (Nat.min_eq_left ha).symm) hs

theorem pulse_projection (e : Pre P Q) (mq : Q.Marked)
    (ha : a ≤ P.n) (hs : s ≤ h) (hb : P.n < b) (hb' : b ≤ Q.n)
    (hp : Q.p b s = a) :
    ∃ f, Emb (P.pulse a s) Q f :=
  ⟨_,e.pulse_emb ha hs hb hb' (fun _ hr hr' =>
    mq.reaches_row (by omega) hb' hp hr hr')⟩

variable [R : Rank h]

theorem Twig.pulse_earlier (tree : Twig P d) (mp : P.Marked)
    (hl : P.Live) (ha : a ≤ d) (hb : d < b) (hb' : b < P.n)
    (hs : 0 < s) (hh : s ≤ h) (hp : P.p b s = a) (hk : 0 < k) :
    (P.expand k).pulse a s ≺ʳ P := by
  let T := P.expand k
  have ht := tree.pos
  have ht' : P.n ≤ T.n := hl.longer hk
  have hdt : d ≤ T.n := by omega
  have key : T.insert T d ≺ʳ P := tree.twice mp hl (.inl (by omega)) hk
  have mt := mp.expand k
  have ins := insert_slot (T.take_pre d) hdt
  have high : (T.insert T d).Marked := insert_marked (T.take_pre d) hdt mt mt
  have hbe : T.n < move (d+1) (T.n-d) b := by rw [move_ge hb];omega
  have hba : b ≤ T.n := by omega
  have hv := ins.back.size hba
  have c : ∀ r, 0 < r → r ≤ s → Chain (T.insert T d) r (move (d+1) (T.n-d) b) a := by
    intro r hr hrs
    have f := (mp.reaches_row hs (Nat.le_of_lt hb') hp hr hrs).expand_old hb' k
    have w := ins.back.path hba f
    rw [move_lt (by omega : a < d+1)] at w
    exact w
  exact ((T.insert_pre T d).pulse_emb (by omega) hh hbe hv c).rank high |>.thenBelow key

theorem Clone.interior (e : Clone P Q a t) (mp : P.Marked)
    (hl : P.Live) (cut : a < P.root) (tree : Twig P d)
    (ha : a ≤ d) (hb : d < b) (hb' : b < P.n) (hs : t < s) (hh : s ≤ h)
    (hp : P.p b s = a) : Q ≼ʳ P := by
  have hn := tree.pos
  have hq := e.rebase.live hl (e.rebase.last (by omega))
  have hs0 : 0 < s := by omega
  apply Weak.of_live_terms hq
  intro k hk
  have lt := tree.pulse_earlier mp hl ha hb hb' hs0 hh hp hk
  have hax : a ≤ (P.expand k).n := by have := hl.longer hk;omega
  have ml := (mp.expand k).pulse hax hh
  have lp := pulse_live e.pos hax hs0 hh
  have rt := pulse_root e.pos hax hs0 hh
  have e' := (e.expand hl cut k).high ((P.expand k).pulse_pre a s) ml lp rt
    (by rw [pulse_top e.pos hax hh];exact hs)
  exact e'.thenBelow lt

end BM.Table
