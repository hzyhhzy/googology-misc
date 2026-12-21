import ParenExtract
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- Moving only the anchor of a detached tail upwards along its
allowed rows gives an embedding over an unchanged prefix. -/
theorem Detached.cover (w : Detached X u m t) (e : Rebase X P t a f)
    (bg : Pre (P.take a) Q) (v : Rebase X Q t b g) (ab : a≤b)
    (low : ∀ ⦃i r⦄, 0<r → Safe u m r i → Chain Q r (g i) (f i)) :
    Emb P Q (combo t a id g) := by
  have hn : (P.take a).n=a := Nat.min_eq_left e.target
  have h := e.length
  have ht := e.source
  have s := v.length
  have first := bg.le
  have copy : ∀ ⦃i⦄, a<i → i≤P.n → combo t a id g i=b+(i-a) := by
    intro i hi hu
    unfold combo
    rw [if_neg (by omega),v.index (by omega) (by omega)]
  refine ⟨by rw [combo_old (Nat.zero_le _)];rfl,?_,?_,?_⟩
  · by_cases l : a<P.n
    · rw [copy l (Nat.le_refl _)];omega
    rw [combo_old (by omega : P.n≤a)];simp;omega
  · intro i j ij hj
    by_cases l : j≤a
    · rw [combo_old l,combo_old (by omega : i≤a)];exact ij
    rw [copy (by omega : a<j) hj]
    by_cases l : i≤a
    · rw [combo_old l];simp;omega
    rw [copy (by omega : a<i) (by omega)];omega
  intro i hi r hr
  by_cases b0 : i≤a
  · rw [combo_old b0,combo_old (Nat.le_trans (P.le _ _) b0),←P.take_p b0]
    exact (Emb.initial bg).edge (by omega) r hr
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤i)
  have t0 : 0<n := by omega
  have tn : t+n≤X.n := by omega
  rw [e.row t0 tn hr,combo_new t0,v.index t0 tn]
  apply Chain.step
  rw [v.row t0 tn hr]
  by_cases y : X.p (t+n) r≤t
  · rw [combo_old (e.old y)];exact low hr (w.safe (by omega) tn hr y)
  have l : X.p (t+n) r≤X.n := Nat.le_trans (X.le _ _) tn
  rw [e.place (by omega) l,combo_new (by omega),Nat.add_sub_of_le (by omega : t≤X.p (t+n) r)]
  exact .refl _

theorem Chart.after (s : Chart X A t k f) (w : Chart A B (t+k) d g) :
    Chart X B t (k+d) (g ∘ f) := by
  refine ⟨by rw [←Nat.add_assoc];exact s.toRebase.comp w.toRebase,?_⟩
  intro i hi
  rw [Function.comp_apply,s.shift hi,w.shift (by omega),Nat.add_assoc]

end BM.Table
