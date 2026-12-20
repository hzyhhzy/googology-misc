import BMMask
/-! Bringing a genuine descent into a new background. A first seam may
retain the newly attached low parents while its high edges are weakened. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Live.take_term (l : P.Live) (hk : 0 < k) :
    (P.expand k).take P.n = P.lower := by
  have e := (l.lower_pre hk).take_eq
  rwa [l.lower_n] at e

theorem Mask.top (m : Mask P Q s f) (hs : s < P.top) : Q.top = P.top := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  apply Q.control_unique
  · right
    rw [m.exact hs,←l.root_eq]
    exact Nat.ne_of_gt (m.pos l.pos (Nat.le_of_lt l.lt))
  intro r hr
  rw [m.exact (Nat.lt_trans hs hr),top_zero hr,m.zero]

theorem Mask.root (m : Mask P Q s f) (hs : s < P.top) : f P.root = Q.root := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  rw [l.root_eq,(m.live l m.last).root_eq,m.top hs,m.exact hs]

theorem Mask.terms (m : Mask P Q s f) (hs : s < P.top) (mq : Q.Marked) (k : Nat) :
    ∃ g, Emb (P.expand k) (Q.expand k) g ∧ ∀ i, i ≤ P.n → g i = f i :=
  m.aligned_old (Nat.lt_of_le_of_lt (Nat.zero_le _) hs) m.last (m.top hs).symm (m.root hs) mq k

theorem Mask.first (m : Mask P Q s f) (hs : s < P.top) (mq : Q.Marked) :
    Emb P.lower Q.lower f ∧ f P.lower.n = Q.lower.n := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hl := m.live l m.last
  obtain ⟨g,e,hg⟩ := m.terms hs mq 1
  have eq : f P.lower.n = Q.lower.n := by rw [l.lower_n,hl.lower_n,m.last]
  refine ⟨((e.pre (l.lower_pre (Nat.succ_pos _))).congr
    (fun i hi => (hg i (by rw [l.lower_n] at hi;exact hi)).symm)).cut
    (hl.lower_pre (Nat.succ_pos _)) (Nat.le_of_eq eq),eq⟩

theorem Mask.recover (m : Mask P Q s f) (hs : s < P.top) (mq : Q.Marked)
    (e : Mask P.lower A s f) (same : SameLow A Q s) : Emb A Q.lower id := by
  obtain ⟨up,last⟩ := m.first hs mq
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have ml := m.live l m.last
  have eq := e.unique (up.clad_mask last s)
    (same.trans ((ml.low_common (by rw [m.top hs];exact hs : s < Q.top)).flip.trans
      (P.lower.clad_low Q.lower s f).flip))
  rw [eq]
  exact up.clad_emb last _

theorem Rebase.cover_desc [R : Rank h] (e : Rebase X P t a f) (my : Y.Marked)
    (mp : P.Marked) (mq : Q.Marked) (old : X.take t = Y.take t) (ht : t ≤ Y.n)
    (desc : Desc Y X) (bg : Emb (P.take a) Q g) {F : Nat → Nat} (up : Emb Y Q F)
    (eq : ∀ i, i ≤ t → g (f i) = F i) (sep : t < Y.n → g a < F (t+1)) : P ≼ʳ Q := by
  have init := e.background
  rw [old] at init
  have ha : (P.take a).n = a := Nat.min_eq_left e.target
  have j := init.join ht
  rw [ha] at j
  let T := (P.take a).join Y t f
  have ebg : T.take a = P.take a := by
    have hh := (P.take a).join_take Y t f
    rwa [ha] at hh
  have mt : T.Marked := j.marked my (by rw [ebg];exact mp.take _)
  apply (e.transport j old ebg.symm (fun _ hi => (retarget_old hi _ _).symm) my mt desc).trans
  apply (j.combine (by rw [ebg];exact bg : Emb (T.take a) Q g) up _ sep).rank mq
  intro i hi
  rw [retarget_old hi,eq _ hi]

theorem Mask.supply [R : Rank h] (m : Mask P Q s f) (hs : s < P.top)
    (mp : P.Marked) (mq : Q.Marked) (mv : V.Marked)
    (reb : Rebase X V P.n Q.n f) (old : X.take P.n = P.lower)
    (e : Mask P.lower (V.take Q.n) s f) (same : SameLow (V.take Q.n) Q s)
    (hk : 0 < k) (desc : Desc (P.expand k) X) : V ≼ʳ Q.expand k := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hl := m.live l m.last
  obtain ⟨F,up,ex⟩ := m.terms hs mq k
  apply reb.cover_desc (mp.expand k) mv (mq.expand k) (old.trans (l.take_term hk).symm)
    (by have := (l.lower_pre hk).le;rw [l.lower_n] at this;exact this) desc
    ((m.recover hs mq e same).extend (hl.lower_pre hk)) up
  · exact fun _ hi => (ex _ hi).symm
  intro hi
  change Q.n < F (P.n+1)
  rw [←m.last,←ex _ (Nat.le_refl _)]
  exact up.mono (Nat.lt_succ_self _) hi

end BM.Table
