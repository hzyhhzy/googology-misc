import BMJoin
/-!
A cover of the source suffix can be combined with a larger already
embedded background, as long as the old reference points agree.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y A : Table h}
  {f g F : Nat → Nat}

def combo (t a : Nat) (F g : Nat → Nat) (x : Nat) :=
  if x ≤ a then F x else g (t+(x-a))

theorem combo_old (hi : i ≤ a) : combo t a F g i = F i := if_pos hi

theorem combo_new (hi : 0 < u) : combo t a F g (a+u) = g (t+u) := by
  rw [combo,if_neg (by omega : ¬a+u ≤ a),Nat.add_sub_cancel_left]

theorem Rebase.combo_eq (e : Rebase X P t a f)
    (eq : ∀ i, i ≤ t → F (f i) = g i) (hi : i ≤ X.n) :
    combo t a F g (f i) = g i := by
  by_cases old : i ≤ t
  · rw [combo_old (e.old old),eq i old]
  rw [e.place (by omega) hi,combo_new (by omega)]
  rw [Nat.add_sub_of_le (by omega : t ≤ i)]

theorem Rebase.combine (e : Rebase X P t a f)
    (bg : Emb (P.take a) Q F) (up : Emb X Q g) (eq : ∀ i, i ≤ t → F (f i) = g i)
    (sep : t < X.n → F a < g (t+1)) : Emb P Q (combo t a F g) := by
  have hn : (P.take a).n = a := Nat.min_eq_left e.target
  have h := e.length
  have ht := e.source
  have mono : ∀ i j, i < j → j ≤ P.n → combo t a F g i < combo t a F g j := by
    intro i j hij hj
    by_cases old : j ≤ a
    · rw [combo_old (by omega : i ≤ a),combo_old old]
      exact bg.mono hij (by omega)
    rw [combo,combo,if_neg old]
    split
    · rename_i h0
      exact Nat.lt_of_le_of_lt (bg.weak h0 (Nat.le_of_eq hn.symm))
        (Nat.lt_of_lt_of_le (sep (by omega)) (up.weak (by omega) (by omega)))
    exact up.mono (by omega) (by omega)
  refine ⟨by rw [combo_old (Nat.zero_le _),bg.zero],?_,fun hij hj => mono _ _ hij hj,?_⟩
  · rcases Nat.eq_or_lt_of_le ht with he|he
    · rw [show P.n=a by omega,combo_old (Nat.le_refl _)]
      exact bg.size (Nat.le_of_eq hn.symm)
    rw [← e.last he,e.combo_eq eq (Nat.le_refl _)]
    exact up.bound
  intro i hi r hr
  by_cases old : i ≤ a
  · rw [combo_old old,combo_old (Nat.le_trans (P.le _ _) old),←P.take_p old]
    exact bg.hit (by omega) _
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
  have hc : 0 < v := by omega
  have hv : t+v ≤ X.n := by omega
  rw [e.row hc hv hr,combo_new hc,e.combo_eq eq (Nat.le_trans (X.le _ _) hv)]
  exact up.hit hv _

theorem Rebase.restore (e : Rebase X P t a f)
    (bg : Pre (P.take a) Q) (up : Emb X Q g) (eq : ∀ i, i ≤ t → f i = g i)
    (sep : t < X.n → a < g (t+1)) : Emb P Q (combo t a _root_.id g) :=
  e.combine (Emb.initial bg) up eq sep

theorem Pre.by_take (e : P.take a = Q.take a) : Pre (P.take a) Q := by
  rw [e]
  exact Q.take_pre _

theorem Pre.small (e : Pre P Q) (hi : i ≤ P.n) : P.take i = Q.take i := by
  rw [← e.take_eq,take_take,Nat.min_eq_right hi]

theorem Pre.initial_of (e : Pre P Q) (i : Nat) : Pre (P.take i) Q :=
  (P.take_pre i).trans e

theorem common_initial (e : P.take a = Q.take a) (h : i ≤ a) (r : Nat) :
    P.p i r = Q.p i r := by rw [← P.take_p h,e,Q.take_p h]

theorem Slot.common (d : Slot P Q a h p q) : P.take a = Q.take a := by
  apply take_same _ (Nat.le_trans d.left d.le) (Nat.le_trans d.right d.ge)
  intro i hi r
  by_cases hr : r ≤ h
  · exact d.fixed (.of_le hi hr)
  rw [P.above (by omega : h < r),Q.above (by omega : h < r)]

end BM.Table
